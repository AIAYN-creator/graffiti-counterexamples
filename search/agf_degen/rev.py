"""rev.py - sweep of the AutoGraphForge conjectures of the form  (inequality) ⇒ (class literals)
against the validated closed-form families of narrow.py / degenerate.py:

    K_n (n >= 2)   K_{a,b} (1 <= a <= b; stars K_{1,n-1}, K_{3,3} included)   P_n (n >= 2)   C_n (n >= 3)

A conjecture  H ⇒ C  is refuted by a member G with H(G) true and C(G) false.  Class membership of every family
member is exact (closed form, see CLASSES).  Invariants are evaluated vectorised (float64) and every candidate witness
is re-checked exactly with Fractions (degenerate.margin) before being reported.

K_{a,b} grid: all pairs with a + b <= DENSE (default 1000) plus the lines where membership changes
(a <= 4, b = a, b = a + 1) up to n = NMAX.  residue of K_{a,b} (no closed form) is computed by run-length
Havel-Hakimi for a + b <= RES_N only; elsewhere it is NaN (hypothesis treated as unknown, never as satisfied).

  python rev.py [--nmax 20000] [--dense 1000] [--json rev_result.json]
"""
import re, json, math, argparse, collections
from fractions import Fraction as Fr
import numpy as np
import degenerate as D, narrow as N

CL = {"cubic", "planar", "tree", "K_4_free", "subcubic", "connected", "cograph", "bipartite", "regular",
      "triangle_free", "claw_free", "eulerian", "chordal", "nontrivial"}

# ---------- class membership (connected families; GraphCalc semantics) ----------
def classes_Kn(n):
    T = np.ones_like(n, dtype=bool)
    return dict(cubic=n == 4, planar=n <= 4, tree=n == 2, K_4_free=n <= 3, subcubic=n <= 4, connected=T, cograph=T,
                bipartite=n == 2, regular=T, triangle_free=n <= 2, claw_free=T, eulerian=n % 2 == 1, chordal=T, nontrivial=T)
def classes_Kab(a, b):
    T = np.ones_like(a, dtype=bool)
    return dict(cubic=(a == 3) & (b == 3), planar=a <= 2, tree=a == 1, K_4_free=T, subcubic=b <= 3, connected=T,
                cograph=T, bipartite=T, regular=a == b, triangle_free=T, claw_free=b <= 2,
                eulerian=(a % 2 == 0) & (b % 2 == 0), chordal=a == 1, nontrivial=T)
def classes_Pn(n):
    T = np.ones_like(n, dtype=bool); F = ~T
    return dict(cubic=F, planar=T, tree=T, K_4_free=T, subcubic=T, connected=T, cograph=n <= 3, bipartite=T,
                regular=n == 2, triangle_free=T, claw_free=T, eulerian=F, chordal=T, nontrivial=T)
def classes_Cn(n):
    T = np.ones_like(n, dtype=bool); F = ~T
    return dict(cubic=F, planar=T, tree=F, K_4_free=T, subcubic=T, connected=T, cograph=n <= 4, bipartite=n % 2 == 0,
                regular=T, triangle_free=n >= 4, claw_free=T, eulerian=T, chordal=n == 3, nontrivial=T)

def hh_residue(D_):
    """Havel-Hakimi residue on a run-length degree multiset {degree: count}."""
    runs = sorted(collections.Counter(D_).items(), reverse=True)        # [(deg, count)] decreasing
    while runs and runs[0][0] > 0:
        d, c = runs[0]; runs = ([(d, c - 1)] if c > 1 else []) + runs[1:]
        need = d; new = []
        for v, k in runs:
            if need == 0: new.append((v, k)); continue
            t = min(k, need); need -= t
            if v - 1 >= 0: new.append((v - 1, t))
            if k - t: new.append((v, k - t))
        if need: return None                                           # not graphical (cannot happen)
        cnt = collections.Counter()
        for v, k in new: cnt[v] += k
        runs = sorted(cnt.items(), reverse=True)
    return sum(k for v, k in runs)

# ---------- family tables ----------
def scalar_table(fn, ns):
    rows = [fn(int(n)) for n in ns]
    return {k: np.array([float(r[k]) for r in rows]) for k in rows[0]}

def kab_pairs(nmax, dense):
    P = set()
    for a in range(1, dense // 2 + 1):
        for b in range(a, dense - a + 1): P.add((a, b))
    for a in range(1, 5):
        for b in range(a, nmax - a + 1): P.add((a, b))
    for a in range(1, nmax // 2 + 1):
        P.add((a, a))
        if 2 * a + 1 <= nmax: P.add((a, a + 1))
    P = sorted(P, key=lambda p: (p[0] + p[1], p[0]))
    return np.array([p[0] for p in P], dtype=np.int64), np.array([p[1] for p in P], dtype=np.int64)

def kab_exact(a, b):
    v = {k: (x.item() if isinstance(x, np.ndarray) else x) for k, x in N.cbip(np.array([a]), np.array([b])).items()}
    v = {k: (int(x) if isinstance(x, float) and not math.isnan(x) and x == int(x) else x) for k, x in v.items()}
    n = a + b
    v.update(average_degree=Fr(2 * a * b, n), harmonic_index=Fr(2 * a * b, n),
             average_shortest_path_length=Fr(2 * a * b + 2 * a * (a - 1) + 2 * b * (b - 1), n * (n - 1)),
             spectral_radius=math.sqrt(a * b), smallest_adjacency_eigenvalue=-math.sqrt(a * b),
             residue=hh_residue([b] * a + [a] * b))
    return v

# ---------- statements ----------
def parse_rev(stmt):
    h, c = stmt.split("⇒", 1); h = h.strip(); c = c.strip()
    if h.startswith("(") and h.endswith(")"): h = h[1:-1]
    _, lhs, r, rhs = D.parse("(nontrivial) ⇒ " + h)
    lits = []
    for t in c.split("&"):
        t = t.strip(); neg = t.startswith("¬"); t = t.lstrip("¬")
        assert t in CL, t; lits.append((t, neg))
    return lhs, r, rhs, lits

def hyp_ok(m, r):
    if r in ("lt", "gt"): return m > 1e-11
    if r == "eq": return np.abs(m) <= 1e-9 if isinstance(m, np.ndarray) else abs(m) <= 1e-9
    return m >= -1e-9

def margin_np(v, lhs, r, rhs):
    L = eval(N.to_np(lhs), {"np": np}, v); R = eval(N.to_np(rhs), {"np": np}, v)
    return {"le": R - L, "ge": L - R, "lt": R - L, "gt": L - R, "eq": L - R}[r]

def concl(cls, lits):
    out = None
    for t, neg in lits:
        x = ~cls[t] if neg else cls[t]; out = x if out is None else (out & x)
    return out

def exact_hyp(v, lhs, r, rhs):
    m = D.margin(v, lhs, r, rhs)        # >= 0 iff the *inequality* holds (strict handled with EPS)
    return m is not None and m >= 0

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--nmax", type=int, default=20000)
    ap.add_argument("--dense", type=int, default=1000); ap.add_argument("--res-n", type=int, default=200)
    ap.add_argument("--json", default="rev_result.json"); ap.add_argument("--conj", default="../agf_alive.json")
    a = ap.parse_args()
    L = json.load(open(a.conj, encoding="utf-8")); rev = []
    for c in L:
        h, cc = c["statement"].split("⇒", 1)
        hw = set(re.findall(r"[A-Za-z_][A-Za-z_0-9]+", h)); cw = set(re.findall(r"[A-Za-z_][A-Za-z_0-9]+", cc))
        if not hw <= CL and cw <= CL: rev.append(c)
    print("reverse implications:", len(rev), flush=True)
    nP = np.arange(2, a.nmax + 1); nC = np.arange(3, a.nmax + 1); nK = np.arange(2, a.nmax + 1)
    fams = {}
    fams["P_n"] = (scalar_table(N.path, nP), classes_Pn(nP), lambda i: ("P", int(nP[i])), lambda i: int(nP[i]))
    fams["C_n"] = (scalar_table(N.cycle, nC), classes_Cn(nC), lambda i: ("C", int(nC[i])), lambda i: int(nC[i]))
    fams["K_n"] = (scalar_table(N.complete, nK), classes_Kn(nK), lambda i: ("K", int(nK[i])), lambda i: int(nK[i]))
    A, B = kab_pairs(a.nmax, a.dense); vk = N.cbip(A, B)
    small = (A + B) <= a.res_n
    vk["residue"] = np.full(A.shape, np.nan)
    vk["residue"][small] = [hh_residue([int(y)] * int(x) + [int(x)] * int(y)) for x, y in zip(A[small], B[small])]
    fams["K_ab"] = (vk, classes_Kab(A, B), lambda i: ("Kab", int(A[i]), int(B[i])), lambda i: int(A[i] + B[i]))
    print("family sizes:", {k: len(next(iter(f[0].values()))) for k, f in fams.items()}, flush=True)
    exact_fn = {"P": lambda w: N.path(w[1]), "C": lambda w: N.cycle(w[1]), "K": lambda w: N.complete(w[1]),
                "Kab": lambda w: kab_exact(w[1], w[2])}
    res = []; nohit = 0
    for k, c in enumerate(rev):
        lhs, r, rhs, lits = parse_rev(c["statement"]); best = None
        for fname, (v, cls, wit, size) in fams.items():
            with np.errstate(invalid="ignore", divide="ignore"):
                m = margin_np(v, lhs, r, rhs)
            m = np.broadcast_to(m, cls["connected"].shape)
            ok = hyp_ok(m, r) & ~concl(cls, lits) & ~np.isnan(m)
            idx = np.flatnonzero(ok)
            if not len(idx): continue
            idx = idx[np.argsort([size(i) for i in idx], kind="stable")][:40]
            for i in idx:                                   # exact re-check, smallest first
                w = wit(int(i)); ve = exact_fn[w[0]](w)
                if exact_hyp(ve, lhs, r, rhs):
                    if best is None or size(int(i)) < best[1]: best = (w, size(int(i)), fname)
                    break
        res.append(dict(id=c["id"], statement=c["statement"], verdict="refuted" if best else "survives",
                        witness=best and "_".join(map(str, best[0])), n=best and best[1]))
        if (k + 1) % 250 == 0: print(f"  {k + 1}/{len(rev)} done, refuted so far:",
                                     sum(x['verdict'] == 'refuted' for x in res), flush=True)
    cnt = collections.Counter(x["verdict"] for x in res)
    print("TOTAL:", dict(cnt))
    by = collections.defaultdict(collections.Counter)
    for x in res: by[x["statement"].split("⇒")[1].strip()][x["verdict"]] += 1
    for k_, v_ in sorted(by.items(), key=lambda t: -sum(t[1].values())): print(f"  {k_:28s} {dict(v_)}")
    json.dump(res, open(a.json, "w", encoding="utf-8"), ensure_ascii=False, indent=1)

if __name__ == "__main__":
    main()
