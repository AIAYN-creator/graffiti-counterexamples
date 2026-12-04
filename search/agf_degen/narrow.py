"""narrow.py - closed-form evaluation of the 110 AutoGraphForge conjectures in the four remaining narrow blocks
(GraphCalc definitions, connected members, as in degenerate.py):

    nontrivial ∧ claw_free ∧ triangle_free -> P_n (n >= 2), C_n (n >= 4)
        (connected, claw-free and triangle-free => max degree <= 2: three neighbours of v would be pairwise
         non-adjacent, i.e. a claw)
    nontrivial ∧ bipartite ∧ claw_free     -> P_n (n >= 2), C_n (n even >= 4)   (bipartite => triangle-free)
    nontrivial ∧ chordal   ∧ regular       -> K_n (n >= 2)
        (a chordal graph has a simplicial vertex v; N[v] is a clique of size d+1 and every u in N[v] has degree d,
         so N[v] is a whole component)
    nontrivial ∧ bipartite ∧ cograph       -> K_{a,b} (1 <= a <= b)
        (a connected cograph on >= 2 vertices is a join A ∨ B; an edge inside A plus any b in B is a triangle)

P_n / C_n use degenerate.path / degenerate.cycle (validated there) plus algebraic_connectivity.
K_n is exact (Fractions).  K_{a,b} is vectorised with numpy over all 1 <= a <= b, a + b <= NMAX; every invariant it
needs is an integer except average_shortest_path_length and spectral_radius, so the sign of each margin is exact
(integer combinations with denominators <= 15 are compared with a 1e-6 slack; the two irrational/rational cases are
decided with exact integer arithmetic, see EXACT_KAB).

  python narrow.py --validate            # closed forms vs gc_brute (exact brute force) on small instances
  python narrow.py [--nmax 20000] [--json narrow_result.json]
"""
import sys, re, json, math, argparse, collections
from fractions import Fraction as Fr
import numpy as np
import degenerate as D

cos, pi = math.cos, math.pi


# ---------------- P_n, C_n: degenerate.py + algebraic connectivity ----------------
def path(n):
    v = D.path(n); v["algebraic_connectivity"] = 2 - 2 * cos(pi / n); return v

def cycle(n):
    v = D.cycle(n); v["algebraic_connectivity"] = 2 - 2 * cos(2 * pi / n); return v


# ---------------- K_n ----------------
def complete(n):
    assert n >= 2
    v = dict(order=n, size=n * (n - 1) // 2, maximum_degree=n - 1, minimum_degree=n - 1, average_degree=Fr(n - 1),
        clique_number=n, chromatic_number=n, independence_number=1, vertex_cover_number=n - 1, matching_number=n // 2,
        edge_cover_number=D.C(n, 2), min_maximal_matching_number=n // 2, domination_number=1, total_domination_number=2,
        independent_domination_number=1, restrained_domination_number=1 if n >= 3 else 2, roman_domination_number=2,
        double_roman_domination_number=3, two_rainbow_domination_number=2, three_rainbow_domination_number=min(n, 3),
        outer_connected_domination_number=1, zero_forcing_number=n - 1, two_forcing_number=max(1, n - 2),
        connected_zero_forcing_number=n - 1, total_zero_forcing_number=n - 1 if n >= 3 else 2,
        positive_semidefinite_zero_forcing_number=n - 1, power_domination_number=1, well_splitting_number=n - 1,
        burning_number=2, vertex_clique_cover_number=1, radius=1, diameter=1, triameter=3 if n >= 3 else 0,
        average_shortest_path_length=Fr(1), harmonic_index=Fr(n, 2), spectral_radius=float(n - 1),
        second_largest_adjacency_eigenvalue=-1.0, smallest_adjacency_eigenvalue=-1.0,
        largest_laplacian_eigenvalue=float(n), zero_adjacency_eigenvalues_count=0, algebraic_connectivity=float(n),
        slater=1, sub_total_domination_number=2, annihilation_number=n // 2, residue=1)
    return v


# ---------------- K_{a,b}, a <= b, vectorised ----------------
def cbip(a, b):
    """a, b: int64 arrays with 1 <= a <= b.  Returns dict of float64 arrays (integers are exact in float64)."""
    a = np.asarray(a, dtype=np.int64); b = np.asarray(b, dtype=np.int64); n = a + b; W = np.where
    one = a == 1; K2 = one & (b == 1)
    f = lambda x: np.broadcast_to(np.asarray(x, dtype=np.float64), a.shape).copy()
    v = dict(order=n, size=a * b, maximum_degree=b, minimum_degree=a, average_degree=2 * a * b / n,
        clique_number=2, chromatic_number=2, independence_number=b, vertex_cover_number=a, matching_number=a,
        edge_cover_number=b, min_maximal_matching_number=a, domination_number=W(one, 1, 2), total_domination_number=2,
        independent_domination_number=a, restrained_domination_number=W(one, n, 2),
        roman_domination_number=W(one, 2, W(a == 2, 3, 4)), double_roman_domination_number=W(one, 3, W(a == 2, 4, 6)),
        two_rainbow_domination_number=W(one, W(n >= 3, b, 2), np.minimum(a, 4)),
        three_rainbow_domination_number=W(one, W(n >= 4, b, n), W(a == 2, W(b >= 3, b, 4), np.minimum(a, 6))),
        outer_connected_domination_number=W(one, b, 2), zero_forcing_number=np.maximum(1, n - 2),
        two_forcing_number=np.maximum(1, n - np.minimum(a, 2) - np.minimum(b, 2)),
        connected_zero_forcing_number=W(one, W(n >= 4, b, 1), n - 2),
        total_zero_forcing_number=W(one, W(n >= 3, b, 2), n - 2),
        positive_semidefinite_zero_forcing_number=a, power_domination_number=W(a <= 2, 1, 2), well_splitting_number=a,
        burning_number=W(a <= 2, 2, 3), vertex_clique_cover_number=b, radius=W(one, 1, 2), diameter=W(K2, 1, 2),
        triameter=W(K2, 0, W(b >= 3, 6, 4)),
        average_shortest_path_length=(2 * a * b + 2 * a * (a - 1) + 2 * b * (b - 1)) / (n * (n - 1)),
        harmonic_index=2 * a * b / n, spectral_radius=np.sqrt(a * b), second_largest_adjacency_eigenvalue=W(K2, -1, 0),
        smallest_adjacency_eigenvalue=-np.sqrt(a * b), largest_laplacian_eigenvalue=n, zero_adjacency_eigenvalues_count=n - 2,
        algebraic_connectivity=W(K2, 2, a), slater=W(one, 1, 2), sub_total_domination_number=2, annihilation_number=b,
        residue=np.nan)
    return {k: f(x) for k, x in v.items()}

# conjectures of the K_{a,b} block whose margin is not an integer combination: decided exactly here
def _exact_d00cc7f3(a, b):
    # (1/15)·triameter + 1 <= ASPL  <=>  (T + 15)·n(n-1) <= 15·S,  S = sum of ordered-pair distances
    n = a + b; T = cbip(a, b)["triameter"].astype(np.int64); S = 2 * a * b + 2 * a * (a - 1) + 2 * b * (b - 1)
    return 15 * S - (T + 15) * n * (n - 1)
def _exact_dd76cd31(a, b):
    # clique - 1 <= spectral_radius  <=>  1 <= sqrt(ab)  <=>  1 <= ab
    return a * b - 1
EXACT_KAB = {"d00cc7f3": _exact_d00cc7f3, "dd76cd31": _exact_dd76cd31}


# ---------------- validation ----------------
def validate():
    import networkx as nx, gc_brute as B
    bad = 0; checked = 0
    def cmp(name, cf, G, extra=None):
        nonlocal bad, checked
        br = B.brute(G); br.update(D.deg_invariants([d for _, d in G.degree()]))
        br["algebraic_connectivity"] = sorted(np.linalg.eigvalsh(nx.laplacian_matrix(G).toarray().astype(float)))[1]
        for k, bv in br.items():
            cv = cf[k]
            if isinstance(cv, np.ndarray): cv = cv.item()
            if cv is None or (isinstance(cv, float) and math.isnan(cv)): continue
            checked += 1
            if bv is None or abs(float(cv) - float(bv)) > 1e-7: bad += 1; print("MISMATCH", name, k, "closed", float(cv), "brute", bv, flush=True)
    for n in range(2, 10): cmp(f"K{n}", complete(n), nx.complete_graph(n))
    for a in range(1, 6):
        for b in range(a, 11 - a):
            cmp(f"K{a},{b}", cbip(np.array([a]), np.array([b])), nx.complete_bipartite_graph(a, b))
    for n in range(2, 13): cmp(f"P{n}", path(n), nx.path_graph(n))
    for n in range(3, 13): cmp(f"C{n}", cycle(n), nx.cycle_graph(n))
    print(f"validation: {checked} values checked, mismatches: {bad}")


# ---------------- classification ----------------
BLOCKS = {"claw_free∧triangle_free": {"claw_free", "triangle_free"}, "bipartite∧claw_free": {"bipartite", "claw_free"},
          "chordal∧regular": {"chordal", "regular"}, "bipartite∧cograph": {"bipartite", "cograph"}}
FAM1 = {"claw_free∧triangle_free": [("P_n", 2, path, lambda n: True), ("C_n", 4, cycle, lambda n: True)],
        "bipartite∧claw_free": [("P_n", 2, path, lambda n: True), ("C_n", 4, cycle, lambda n: n % 2 == 0)],
        "chordal∧regular": [("K_n", 2, complete, lambda n: True)]}

def first_violation_1d(c, fams, nmax):
    _, lhs, r, rhs = D.parse(c["statement"]); tight = []
    for fam, n0, fn, keep in fams:
        mins = None
        for n in range(n0, nmax + 1):
            if not keep(n): continue
            m = D.margin(fn(n), lhs, r, rhs)
            if m < -D.EPS: return (fam, n, m), None
            if mins is None or m < mins[0]: mins = (m, n)
        tight.append((fam, mins))
    return None, tight

def to_np(expr):
    return re.sub(r"Fr\((\d+),(\d+)\)", r"(\1/\2)", expr)

def kab_sweep_all(conjs, nmax, per_chunk=400_000):
    """One pass over all 1 <= a <= b, a + b <= nmax (chunks of ~per_chunk pairs); for every conjecture returns
    (first witness (a, b) or None, (min margin, argmin))."""
    P = []
    for c in conjs:
        _, lhs, r, rhs = D.parse(c["statement"]); P.append((c["id"], to_np(lhs), r, to_np(rhs)))
    best = {i: (math.inf, None) for i, *_ in P}; wit = {i: None for i, *_ in P}
    def pairs():
        A, Bm, cnt = [], [], 0
        for a in range(1, nmax // 2 + 1):
            bs = np.arange(a, nmax - a + 1, dtype=np.int64); A.append(np.full(bs.shape, a, dtype=np.int64)); Bm.append(bs)
            cnt += len(bs)
            if cnt >= per_chunk: yield np.concatenate(A), np.concatenate(Bm); A, Bm, cnt = [], [], 0
        if A: yield np.concatenate(A), np.concatenate(Bm)
    for A, Bm in pairs():
        v = cbip(A, Bm)
        for i, L, r, R in P:
            if i in EXACT_KAB:
                m = EXACT_KAB[i](A, Bm).astype(np.float64); bad = m < 0
            else:
                lv = np.broadcast_to(eval(L, {"np": np}, v), A.shape); rv = np.broadcast_to(eval(R, {"np": np}, v), A.shape)
                m = {"le": rv - lv, "ge": lv - rv, "lt": rv - lv, "gt": lv - rv, "eq": -np.abs(lv - rv)}[r]
                bad = (m <= 1e-6) if r in ("lt", "gt") else (m < -1e-6)
            k = int(np.argmin(m))
            if m[k] < best[i][0]: best[i] = (float(m[k]), (int(A[k]), int(Bm[k])))
            if wit[i] is None and bad.any():
                j = int(np.argmax(bad)); wit[i] = (int(A[j]), int(Bm[j]))
    return wit, best

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--validate", action="store_true")
    ap.add_argument("--nmax", type=int, default=20000); ap.add_argument("--json", default="narrow_result.json")
    ap.add_argument("--conj", default="../agf_alive.json"); a = ap.parse_args()
    if a.validate: validate(); return
    Dj = json.load(open(a.conj, encoding="utf-8")); out = {}
    for b, req in BLOCKS.items():
        conjs = [c for c in Dj if "⇒" in c["statement"] and
                 set(re.findall(r"\(([a-zA-Z_0-9]+)\)", c["statement"].split("⇒")[0])) - {"nontrivial"} == req]
        res = []
        for c in conjs:
            if b not in FAM1: continue
            if b in FAM1:
                wit, tight = first_violation_1d(c, FAM1[b], a.nmax)
                res.append(dict(id=c["id"], statement=c["statement"], verdict="refuted" if wit else "true",
                                witness=wit and f"{wit[0]} n={wit[1]}", min_margin=None if wit else
                                {f: (float(m), n) for f, (m, n) in tight}))
            else:
                wit, best = kab_sweep(c, a.nmax)
                res.append(dict(id=c["id"], statement=c["statement"], verdict="refuted" if wit else "true",
                                witness=wit and f"K_{{{wit[0]},{wit[1]}}}", min_margin=best))
            print(f"[{b}] {c['id']} {res[-1]['verdict']} {res[-1]['witness'] or ''}", flush=True)
        if b not in FAM1:
            wit, best = kab_sweep_all(conjs, a.nmax)
            for c in conjs:
                w = wit[c["id"]]
                res.append(dict(id=c["id"], statement=c["statement"], verdict="refuted" if w else "true",
                                witness=w and f"K_{{{w[0]},{w[1]}}}", min_margin=best[c["id"]]))
                print(f"[{b}] {c['id']} {res[-1]['verdict']} {res[-1]['witness'] or ''}", flush=True)
        out[b] = res
        print(f"== {b}: {len(res)} -> {dict(collections.Counter(x['verdict'] for x in res))}", flush=True)
    json.dump(out, open(a.json, "w", encoding="utf-8"), ensure_ascii=False, indent=1)

if __name__ == "__main__":
    main()
