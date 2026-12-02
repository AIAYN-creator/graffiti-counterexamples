// yblock_anneal.cpp - focused simulated annealing for UNSAT mixed formulas F that expand (G1 Y-blocks)
// into (4,B3)-CNF = 4-regular graphs of the extremal family for TXG-2020 (r = 4).
//
// Build:  g++ -O3 -march=native -std=c++17 -o yblock_anneal yblock_anneal.cpp
// Run  :  yblock_anneal --k 26 --iters 2000000 --seed 1 [--a 36] [--T0 1.0] [--T1 0.02] [--out DIR]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <vector>
#include <array>
#include <string>
#include <random>
#include <algorithm>
#include <numeric>
#include <chrono>
using namespace std;
typedef uint64_t u64;

static int K = 26, A_TYPE = -1; static long long ITERS = 1000000; static u64 SEED = 1;
static double T0 = 1.0, T1 = 0.02; static string OUTDIR = "."; static long long CHECK = 0, TARGET = 0; static string INIT;
static mt19937_64 rng;
static inline u64 rnd(u64 n) { return rng() % n; }
static inline double urand() { return (rng() >> 11) * (1.0 / 9007199254740992.0); }
static inline int popc(u64 x) { return __builtin_popcountll(x); }

// ---------------- formula ----------------
struct Clause { vector<int> lits; u64 mask = 0, val = 0; };
static vector<Clause> cl; static vector<int> cls3, cls4; static vector<int> ltype;   // 0 = type A, 1 = type B
static void cube(const vector<int>& L, u64& mask, u64& val) {
    mask = val = 0;
    for (int l : L) { u64 b = 1ULL << (abs(l) - 1); mask |= b; if (l < 0) val |= b; }
}
static bool distinctVars(const vector<int>& L) {
    for (size_t i = 0; i < L.size(); ++i) for (size_t j = i + 1; j < L.size(); ++j) if (abs(L[i]) == abs(L[j])) return false;
    return true;
}

// ---------------- bit-sliced counter ----------------
static const int NP = 6;
static u64 NW, WFULL;
static vector<u64> P[NP];
static long long S = 0;
struct WCube { u64 hm, hv, low; };
static WCube wcube(u64 mask, u64 val) {
    WCube c; c.hm = mask >> 6; c.hv = val >> 6; u64 lm = mask & 63, lv = val & 63; c.low = 0;
    for (int b = 0; b < 64; ++b) if (((u64)b & lm) == lv) c.low |= 1ULL << b;
    return c;
}
template <class F> static inline void forWords(const WCube& c, F f) {
    u64 fr = WFULL & ~c.hm, s = 0;
    do { f(s | c.hv); s = (s - fr) & fr; } while (s != 0);
}
static inline u64 any12345(u64 w) { return P[1][w] | P[2][w] | P[3][w] | P[4][w] | P[5][w]; }
static inline u64 is0(u64 w) { return ~(P[0][w] | any12345(w)); }
static inline void incW(u64 w, u64 m) { u64 c = m; for (int p = 0; p < NP && c; ++p) { u64 t = P[p][w] & c; P[p][w] ^= c; c = t; } }
static inline void decW(u64 w, u64 m) { u64 b = m; for (int p = 0; p < NP && b; ++p) { u64 t = ~P[p][w] & b; P[p][w] ^= b; b = t; } }
static void fullRecount() {
    for (int p = 0; p < NP; ++p) fill(P[p].begin(), P[p].end(), 0);
    for (auto& c : cl) { WCube q = wcube(c.mask, c.val); forWords(q, [&](u64 w) { incW(w, q.low); }); }
    S = 0; for (u64 w = 0; w < NW; ++w) S += popc(is0(w));
}

// ---------------- moves: generic change of up to 3 clauses ----------------
struct Change { int c; vector<int> nl; u64 om = 0, ov = 0, nm = 0, nv = 0; };
static bool prepare(vector<Change>& ch) {
    for (auto& x : ch) { if (!distinctVars(x.nl)) return false; x.om = cl[x.c].mask; x.ov = cl[x.c].val; cube(x.nl, x.nm, x.nv); }
    return true;
}
static long long deltaSurvivors(const vector<Change>& ch) {
    int no = ch.size(); vector<WCube> cb; vector<int> isNew;
    for (auto& x : ch) { cb.push_back(wcube(x.om, x.ov)); isNew.push_back(0); }
    for (auto& x : ch) { cb.push_back(wcube(x.nm, x.nv)); isNew.push_back(1); }
    int nc = cb.size(); long long gained = 0, lost = 0;
    for (int t = 0; t < nc; ++t) {
        forWords(cb[t], [&](u64 w) {
            for (int u = 0; u < t; ++u) if ((w & cb[u].hm) == cb[u].hv) return;
            u64 o[3] = {0, 0, 0}, nw = 0;
            for (int u = 0; u < nc; ++u) if ((w & cb[u].hm) == cb[u].hv) { if (isNew[u]) nw |= cb[u].low; else o[u] = cb[u].low; }
            u64 lo = o[0] ^ o[1] ^ o[2], hi = (o[0] & o[1]) | (o[0] & o[2]) | (o[1] & o[2]);
            u64 ex1 = lo & ~hi, ex2 = ~lo & hi, ex3 = lo & hi;
            u64 hiP = P[2][w] | P[3][w] | P[4][w] | P[5][w];
            u64 c1 = P[0][w] & ~P[1][w] & ~hiP, c2 = ~P[0][w] & P[1][w] & ~hiP, c3 = P[0][w] & P[1][w] & ~hiP;
            u64 z = ~(P[0][w] | P[1][w] | hiP);
            gained += popc(~nw & ((ex1 & c1) | (ex2 & c2) | (ex3 & c3)));
            lost += popc(nw & z);
        });
    }
    (void)no; return gained - lost;
}
static void applyChange(const vector<Change>& ch, long long d) {
    for (auto& x : ch) { WCube q = wcube(x.om, x.ov); forWords(q, [&](u64 w) { decW(w, q.low); }); }
    for (auto& x : ch) { WCube q = wcube(x.nm, x.nv); forWords(q, [&](u64 w) { incW(w, q.low); }); }
    for (auto& x : ch) { cl[x.c].lits = x.nl; cl[x.c].mask = x.nm; cl[x.c].val = x.nv; }
    S += d;
}

// ---------------- survivor sampling ----------------
static vector<u64> cache;
static inline bool alive(u64 s) { return (is0(s >> 6) >> (s & 63)) & 1ULL; }
static u64 randomBit(u64 x) { int c = popc(x), r = rnd(c); while (r--) x &= x - 1; return __builtin_ctzll(x); }
static bool pickSurvivor(u64& out) {
    if (S <= 0) return false;
    if ((double)S * 64.0 * 64.0 >= (double)NW * 64.0) {
        u64 s = rnd(NW);
        for (u64 t = 0; t < NW; ++t) { u64 w = (s + t) & WFULL; u64 z = is0(w); if (z) { out = (w << 6) | randomBit(z); return true; } }
        return false;
    }
    while (!cache.empty()) { size_t i = rnd(cache.size()); u64 x = cache[i]; cache[i] = cache.back(); cache.pop_back(); if (alive(x)) { out = x; return true; } }
    for (u64 w = 0; w < NW && cache.size() < (1u << 16); ++w) { u64 z = is0(w); while (z) { int b = __builtin_ctzll(z); z &= z - 1; cache.push_back((w << 6) | b); } }
    if (cache.empty()) return false;
    out = cache[rnd(cache.size())]; return true;
}
static inline bool litTrue(int l, u64 s) { return (((s >> (abs(l) - 1)) & 1ULL) != 0) == (l > 0); }
static inline int lit(int L) { int v = L / 2 + 1; return (L & 1) ? -v : v; }

static bool moveFocused(vector<Change>& ch) {
    u64 s; if (!pickSurvivor(s)) return false;
    int m = cl.size(), mn = 99; vector<int> tr(m);
    for (int i = 0; i < m; ++i) { int t = 0; for (int l : cl[i].lits) t += litTrue(l, s); tr[i] = t; mn = min(mn, t); }
    vector<int> cand;
    if (urand() < 0.7) { for (int i = 0; i < m; ++i) if (tr[i] == mn) cand.push_back(i); } else { cand.resize(m); iota(cand.begin(), cand.end(), 0); }
    int i = cand[rnd(cand.size())];
    vector<int> pa; for (int p = 0; p < (int)cl[i].lits.size(); ++p) if (litTrue(cl[i].lits[p], s)) pa.push_back(p);
    int a = pa[rnd(pa.size())];
    const vector<int>& same = cl[i].lits.size() == 3 ? cls3 : cls4;
    vector<pair<int,int>> jb;
    for (int j : same) if (j != i) for (int b = 0; b < (int)cl[j].lits.size(); ++b) if (!litTrue(cl[j].lits[b], s)) jb.push_back({j, b});
    if (jb.empty()) return false;
    auto pr = jb[rnd(jb.size())]; int j = pr.first, b = pr.second;
    vector<int> ni = cl[i].lits, nj = cl[j].lits; swap(ni[a], nj[b]);
    ch.clear(); ch.push_back({i, ni}); ch.push_back({j, nj}); return prepare(ch);
}
static bool moveRandom(vector<Change>& ch) {
    const vector<int>& same = (!cls3.empty() && urand() < (double)cls3.size() / cl.size()) ? cls3 : cls4;
    if (same.size() < 2) return false;
    int i = same[rnd(same.size())], j = same[rnd(same.size())]; if (i == j) return false;
    vector<int> ni = cl[i].lits, nj = cl[j].lits; swap(ni[rnd(ni.size())], nj[rnd(nj.size())]);
    ch.clear(); ch.push_back({i, ni}); ch.push_back({j, nj}); return prepare(ch);
}
static int pendA = -1, pendB = -1;
static bool moveType(vector<Change>& ch) {
    vector<int> As, Bs; for (int L = 0; L < 2 * K; ++L) (ltype[L] == 0 ? As : Bs).push_back(L);
    if (As.empty() || Bs.empty()) return false;
    int la = As[rnd(As.size())], lb = Bs[rnd(Bs.size())], l = lit(la), lp = lit(lb);
    int c3 = -1, p3 = -1; vector<pair<int,int>> occ;
    for (int c : cls3) for (int p = 0; p < 3; ++p) if (cl[c].lits[p] == l) { c3 = c; p3 = p; }
    for (int c : cls4) for (int p = 0; p < 4; ++p) if (cl[c].lits[p] == lp) occ.push_back({c, p});
    if (c3 < 0 || occ.size() != 3) return false;
    shuffle(occ.begin(), occ.end(), rng);
    vector<int> n3 = cl[c3].lits; n3[p3] = lp;
    vector<int> e1 = cl[occ[0].first].lits, e2 = cl[occ[1].first].lits; e1[occ[0].second] = l; e2[occ[1].second] = l;
    ch.clear(); ch.push_back({c3, n3}); ch.push_back({occ[0].first, e1}); ch.push_back({occ[1].first, e2});
    if (!prepare(ch)) return false;
    pendA = la; pendB = lb; return true;
}

// ---------------- init ----------------
static void init() {
    int a = A_TYPE;
    if (a < 0) { for (a = 2 * K; a >= 0; --a) if (a % 9 == 0 && (a % 2) == (K % 2)) break; }
    if (a < 0 || a > 2 * K || a % 9 || (a % 2) != (K % 2)) { fprintf(stderr, "invalid --a (need a%%9==0, a%%2==k%%2, 0<=a<=2k)\n"); exit(1); }
    A_TYPE = a;
    vector<int> L(2 * K); iota(L.begin(), L.end(), 0); shuffle(L.begin(), L.end(), rng);
    ltype.assign(2 * K, 1); for (int i = 0; i < a; ++i) ltype[L[i]] = 0;
    vector<int> s3, s4;
    for (int x = 0; x < 2 * K; ++x) { if (ltype[x] == 0) { s3.push_back(lit(x)); s4.push_back(lit(x)); } else for (int t = 0; t < 3; ++t) s4.push_back(lit(x)); }
    for (int tries = 0;; ++tries) {
        shuffle(s3.begin(), s3.end(), rng); shuffle(s4.begin(), s4.end(), rng);
        cl.clear(); cls3.clear(); cls4.clear();
        for (size_t i = 0; i < s3.size(); i += 3) { Clause c; for (int t = 0; t < 3; ++t) c.lits.push_back(s3[i + t]); cls3.push_back(cl.size()); cl.push_back(c); }
        for (size_t i = 0; i < s4.size(); i += 4) { Clause c; for (int t = 0; t < 4; ++t) c.lits.push_back(s4[i + t]); cls4.push_back(cl.size()); cl.push_back(c); }
        for (int it = 0; it < 200000; ++it) {
            vector<int> bad; for (int i = 0; i < (int)cl.size(); ++i) if (!distinctVars(cl[i].lits)) bad.push_back(i);
            if (bad.empty()) break;
            int i = bad[rnd(bad.size())]; const vector<int>& same = cl[i].lits.size() == 3 ? cls3 : cls4;
            int j = same[rnd(same.size())]; swap(cl[i].lits[rnd(cl[i].lits.size())], cl[j].lits[rnd(cl[j].lits.size())]);
        }
        bool ok = true; for (auto& c : cl) ok &= distinctVars(c.lits);
        if (ok) break;
        if (tries > 100) { fprintf(stderr, "could not build an initial formula\n"); exit(1); }
    }
    for (auto& c : cl) cube(c.lits, c.mask, c.val);
    if (cl.size() >= 64) { fprintf(stderr, "too many clauses for 6 planes\n"); exit(1); }
}

// ---------------- --init FILE: start from a given mixed formula (e.g. make_seed.py) ----------------
static void loadInit(const string& path) {
    FILE* f = fopen(path.c_str(), "rb"); if (!f) { perror(path.c_str()); exit(1); }
    string txt; char buf[65536]; size_t r; while ((r = fread(buf, 1, sizeof buf, f)) > 0) txt.append(buf, r); fclose(f);
    size_t p = txt.find("\"F_clauses\""); if (p == string::npos) { fprintf(stderr, "--init: no F_clauses\n"); exit(1); }
    p = txt.find('[', p); int depth = 0; vector<vector<int>> F; vector<int> cur;
    for (; p < txt.size(); ++p) {
        char c = txt[p];
        if (c == '[') { if (++depth == 2) cur.clear(); }
        else if (c == ']') { if (depth == 2) F.push_back(cur); if (--depth == 0) break; }
        else if (c == '-' || isdigit((unsigned char)c)) { char* e; long v = strtol(txt.c_str() + p, &e, 10); cur.push_back((int)v); p = e - txt.c_str() - 1; }
    }
    int k = 0; for (auto& c : F) for (int l : c) k = max(k, abs(l));
    if (k < 9 || k > 32) { fprintf(stderr, "--init: k=%d out of range\n", k); exit(1); }
    K = k; vector<int> n3(2 * K, 0), n4(2 * K, 0);
    auto idx = [](int l) { return 2 * (abs(l) - 1) + (l < 0 ? 1 : 0); };
    cl.clear(); cls3.clear(); cls4.clear();
    for (auto& c : F) {
        if ((c.size() != 3 && c.size() != 4) || !distinctVars(c)) { fprintf(stderr, "--init: bad clause\n"); exit(1); }
        for (int l : c) (c.size() == 3 ? n3 : n4)[idx(l)]++;
        Clause C; C.lits = c; (c.size() == 3 ? cls3 : cls4).push_back(cl.size()); cl.push_back(C);
    }
    ltype.assign(2 * K, 0); int a = 0;
    for (int L = 0; L < 2 * K; ++L) {
        if (n3[L] == 1 && n4[L] == 1) { ltype[L] = 0; ++a; }
        else if (n3[L] == 0 && n4[L] == 3) ltype[L] = 1;
        else { fprintf(stderr, "--init: literal %d has (n3,n4)=(%d,%d), need (1,1) or (0,3)\n", lit(L), n3[L], n4[L]); exit(1); }
    }
    if (a % 9 || (a % 2) != (K % 2)) { fprintf(stderr, "--init: a=%d violates a%%9==0, a%%2==k%%2\n", a); exit(1); }
    A_TYPE = a;
    for (auto& c : cl) cube(c.lits, c.mask, c.val);
    if (cl.size() >= 64) { fprintf(stderr, "too many clauses for 6 planes\n"); exit(1); }
    printf("--init %s: k=%d a=%d, %zu clauses\n", path.c_str(), K, a, cl.size());
}

// ---------------- G1 expansion + G2 connectivity ----------------
struct DSU { vector<int> p; DSU(int n) : p(n) { iota(p.begin(), p.end(), 0); } int f(int x) { return p[x] == x ? x : p[x] = f(p[x]); } void u(int a, int b) { p[f(a)] = f(b); } };
static vector<int> compOf3() {
    DSU d(K + cl.size()); for (size_t c = 0; c < cl.size(); ++c) for (int l : cl[c].lits) d.u(K + c, abs(l) - 1);
    vector<int> r; for (int c : cls3) r.push_back(d.f(K + c)); return r;
}
static vector<array<int,3>> groupY() {
    vector<int> comp = compOf3(), order(cls3.size()); iota(order.begin(), order.end(), 0);
    stable_sort(order.begin(), order.end(), [&](int x, int y) { return comp[x] < comp[y]; });
    int T = cls3.size() / 3; vector<array<int,3>> tr(T);
    for (int idx = 0; idx < (int)order.size(); ++idx) tr[idx % T][idx / T] = cls3[order[idx]];
    return tr;
}
static void expandG(const vector<array<int,3>>& tr, vector<vector<int>>& G, int& KG) {
    G.clear(); KG = K + tr.size();
    for (size_t t = 0; t < tr.size(); ++t) { int y = K + 1 + t;
        for (int c : tr[t]) { auto a = cl[c].lits; a.push_back(y); G.push_back(a); auto b = cl[c].lits; b.push_back(-y); G.push_back(b); } }
    for (int c : cls4) G.push_back(cl[c].lits);
}
static int componentsG(const vector<vector<int>>& G, int KG) {
    DSU d(KG + G.size()); for (size_t c = 0; c < G.size(); ++c) for (int l : G[c]) d.u(KG + c, abs(l) - 1);
    int comps = 0; for (int x = 0; x < (int)(KG + G.size()); ++x) comps += (d.f(x) == x); return comps;
}
static bool connectG2(vector<vector<int>>& G, int& KG) {
    for (int attempt = 0; attempt < 20000; ++attempt) {
        expandG(groupY(), G, KG);
        if (componentsG(G, KG) == 1) return true;
        DSU d(K + cl.size()); for (size_t c = 0; c < cl.size(); ++c) for (int l : cl[c].lits) d.u(K + c, abs(l) - 1);
        int i = rnd(cl.size()), j = rnd(cl.size());
        if (cl[i].lits.size() != cl[j].lits.size() || d.f(K + i) == d.f(K + j)) continue;
        vector<int> ni = cl[i].lits, nj = cl[j].lits; swap(ni[rnd(ni.size())], nj[rnd(nj.size())]);
        vector<Change> ch; ch.push_back({i, ni}); ch.push_back({j, nj});
        if (!prepare(ch)) continue;
        long long dS = deltaSurvivors(ch);
        if (dS == 0) applyChange(ch, dS);
    }
    return false;
}
static void writeJSON(const string& path, long long sat, bool connected, const vector<vector<int>>& G, int KG) {
    FILE* f = fopen(path.c_str(), "w"); if (!f) { perror("fopen"); return; }
    auto arr = [&](const vector<int>& v) { fprintf(f, "["); for (size_t i = 0; i < v.size(); ++i) fprintf(f, i ? ",%d" : "%d", v[i]); fprintf(f, "]"); };
    fprintf(f, "{\n \"r\": 4, \"k_F\": %d, \"a_typeA\": %d, \"seed\": %llu, \"sat_count_F\": %lld,\n \"K_G\": %d, \"n_graph\": %d, \"graph_connected\": %s,\n \"F_clauses\": [",
            K, A_TYPE, (unsigned long long)SEED, sat, KG, 7 * KG / 2, connected ? "true" : "false");
    for (size_t c = 0; c < cl.size(); ++c) { if (c) fprintf(f, ","); arr(cl[c].lits); }
    fprintf(f, "],\n \"G_clauses\": [");
    for (size_t c = 0; c < G.size(); ++c) { if (c) fprintf(f, ","); arr(G[c]); }
    fprintf(f, "]\n}\n"); fclose(f);
}

static long long bruteSAT() {
    long long s = 0;
    for (u64 x = 0; x < (1ULL << K); ++x) { bool ok = true; for (auto& c : cl) if ((x & c.mask) == c.val) { ok = false; break; } s += ok; }
    return s;
}

int main(int argc, char** argv) {
    for (int i = 1; i + 1 < argc; i += 2) {
        string o = argv[i]; const char* v = argv[i + 1];
        if (o == "--k") K = atoi(v); else if (o == "--iters") ITERS = atoll(v); else if (o == "--seed") SEED = strtoull(v, 0, 10);
        else if (o == "--a") A_TYPE = atoi(v); else if (o == "--T0") T0 = atof(v); else if (o == "--T1") T1 = atof(v);
        else if (o == "--out") OUTDIR = v; else if (o == "--check") CHECK = atoll(v); else if (o == "--target") TARGET = atoll(v);
        else if (o == "--init") INIT = v;
        else { fprintf(stderr, "unknown option %s\n", o.c_str()); return 1; }
    }
    if (!INIT.empty()) loadInit(INIT);
    if (K < 9 || K > 32) { fprintf(stderr, "--k must be in [9,32]\n"); return 1; }
    rng.seed(SEED); NW = 1ULL << (K - 6); WFULL = NW - 1;
    for (int p = 0; p < NP; ++p) P[p].assign(NW, 0);
    if (INIT.empty()) init();
    fullRecount();
    int KGp = K + A_TYPE / 9;
    printf("k_F=%d a=%d  #3-clauses=%zu #4-clauses=%zu  ->  K_G=%d, graph n=%d, (4,B3) clauses=%d\n", K, A_TYPE, cls3.size(), cls4.size(), KGp, 7 * KGp / 2, 3 * KGp / 2);
    printf("initial #SAT=%lld (%.4f%%)\n", S, 100.0 * S / (double)(1ULL << K)); fflush(stdout);
    long long best = S; vector<vector<int>> bestF; for (auto& c : cl) bestF.push_back(c.lits);
    auto t0 = chrono::steady_clock::now(); double lnr = log(T1 / T0); long long it;
    for (it = 0; it < ITERS && S > TARGET; ++it) {
        double T = T0 * exp(lnr * (double)it / (double)max(1LL, ITERS - 1));
        vector<Change> ch; double u = urand(); bool ok, typeMove = false;
        if (u < 0.80) ok = moveFocused(ch); else if (u < 0.90) { ok = moveType(ch); typeMove = true; } else ok = moveRandom(ch);
        if (!ok) continue;
        long long d = deltaSurvivors(ch);
        double o0 = log2(1.0 + S), o1 = log2(1.0 + S + d);
        if (o1 <= o0 || urand() < exp((o0 - o1) / T)) {
            applyChange(ch, d);
            if (typeMove) { ltype[pendA] = 1; ltype[pendB] = 0; }
            if (S < best) { best = S; bestF.clear(); for (auto& c : cl) bestF.push_back(c.lits); }
        }
        if (CHECK && it % CHECK == 0) {
            long long b = bruteSAT();
            if (b != S) { fprintf(stderr, "CHECK FAILED it=%lld incremental=%lld brute=%lld\n", it, S, b); return 2; }
        }
        if (it % 20000 == 0) {
            double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            printf("it=%lld T=%.4f #SAT=%lld best=%lld (%.6f%%)  %.0fs\n", it, T, S, best, 100.0 * best / (double)(1ULL << K), el); fflush(stdout);
        }
    }
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("done: iters=%lld #SAT=%lld best=%lld  %.1fs (%.2f ms/iter)\n", it, S, best, el, 1000.0 * el / max(1LL, it));
    char buf[512]; vector<vector<int>> G; int KG;
    if (S <= TARGET) {
        bool conn = connectG2(G, KG);
        snprintf(buf, sizeof buf, "%s/%s_k%d_a%d_s%llu.json", OUTDIR.c_str(), S == 0 ? "unsat" : "target", K, A_TYPE, (unsigned long long)SEED);
        writeJSON(buf, S, conn, G, KG);
        printf("%s: #SAT=%lld K_G=%d n=%d connected=%s -> %s\n", S == 0 ? "UNSAT FOUND" : "TARGET REACHED (test mode)",
               S, KG, 7 * KG / 2, conn ? "yes" : "NO", buf);
        return 0;
    }
    for (size_t c = 0; c < cl.size(); ++c) { cl[c].lits = bestF[c]; cube(cl[c].lits, cl[c].mask, cl[c].val); }
    fullRecount(); expandG(groupY(), G, KG);
    snprintf(buf, sizeof buf, "%s/best_k%d_a%d_s%llu.json", OUTDIR.c_str(), K, A_TYPE, (unsigned long long)SEED);
    writeJSON(buf, S, componentsG(G, KG) == 1, G, KG);
    printf("best-so-far (#SAT=%lld) -> %s\n", S, buf);
    return 0;
}
