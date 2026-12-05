"""fast.py - exact GraphCalc invariants for graphs on <= ~24 vertices, much faster than gc_brute's subset enumeration.

Same definitions as gc_brute.py (validated against it by  python fast.py --validate):
  * forcing-type minima by *lazy implicit hitting sets*: solve a MaxSAT hitting-set problem, compute the closure of
    the optimum S; if it fails, the obstruction (fort) W = V \\ cl(S) must be hit by every feasible set -> add the
    clause OR_{v in W} x_v and repeat.  Valid because every closure used is monotone and idempotent:
      k-forcing / ZF:  S' ∩ W = ∅  =>  cl_k(S') ∩ W = ∅
      PSD:             same with the PSD closure
      power dom.:      S' ∩ N[W] = ∅  =>  N[S'] ∩ W = ∅  =>  cl(N[S']) ∩ W = ∅
    connected ZF adds connectivity cuts  (x_c ∧ x_u -> OR N(C)),  C = component of G[S] containing c, u ∉ C;
    total ZF adds the static clauses  x_v -> OR_{u ∈ N(v)} x_u;
    outer-connected domination: domination clauses, complement nonempty, and cuts (¬x_c1 ∧ ¬x_c2 -> OR_{w∈N(C1)} ¬x_w)
    for two components C1 ∋ c1, C2 ∋ c2 of G - S.
  * burning number: SAT for T = lb, lb+1, ...: at most one centre per round t, round-t centre covers radius T - t
    (the covering form used by gc_brute.burning, repeats allowed);
  * vertex clique cover: MaxSAT set cover by maximal cliques;  independence: MaxSAT vertex cover;
  * well-splitting: bitmask enumeration by size (values are tiny on the families swept).
"""
import itertools, math, sys, random
from fractions import Fraction as Fr
import networkx as nx, numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from pysat.solvers import Cadical153
import gc_brute as B, degenerate as D

# ---------- bitmask helpers ----------
def nbmasks(G, V):
    ix = {v: i for i, v in enumerate(V)}
    return [sum(1 << ix[u] for u in G[v]) for v in V]

def close_k(nb, S, k, full):
    while True:
        add = 0; m = S
        while m:
            b = m & -m; v = b.bit_length() - 1; m ^= b
            w = nb[v] & ~S
            if w and bin(w).count("1") <= k: add |= w
        if not add: return S
        S |= add

def comps_of(nb, mask):
    out = []
    while mask:
        b = mask & -mask; C = b; fr = b
        while fr:
            nf = 0; m = fr
            while m:
                bb = m & -m; m ^= bb; nf |= nb[bb.bit_length() - 1]
            fr = nf & mask & ~C; C |= fr
        out.append(C); mask &= ~C
    return out

def close_psd(nb, S, full):
    while True:
        new = 0
        for C in comps_of(nb, full & ~S):
            m = S
            while m:
                b = m & -m; m ^= b; w = nb[b.bit_length() - 1] & C
                if w and w & (w - 1) == 0: new |= w
        if not new: return S
        S |= new

def bits(m):
    out = []
    while m:
        b = m & -m; out.append(b.bit_length() - 1); m ^= b
    return out

# ---------- lazy hitting set ----------
def lazy_min(n, static, check):
    """min |S| subject to static clauses + cuts produced by check(S) (returns list of clauses or [] if feasible)."""
    hard = [list(c) for c in static]
    while True:
        W = WCNF()
        for c in hard: W.append(c)
        for v in range(n): W.append([-(v + 1)], weight=1)
        with RC2(W) as r:
            sol = r.compute()
            if sol is None: return None
        S = sum(1 << (l - 1) for l in sol if 0 < l <= n)
        cuts = check(S)
        if not cuts: return bin(S).count("1")
        hard += cuts

def mask_clause(W): return [v + 1 for v in bits(W)]

def min_fort(W, cl, full):
    r"""shrink the obstruction W = V \ cl(S): for v in W, V \ cl(V \ (W - v)) is again an obstruction inside W - v
    (any set avoiding it closes inside V minus it), keep it when nonempty.  Returns an inclusion-minimal obstruction."""
    for v in bits(W):
        if not W >> v & 1: continue
        F = full & ~cl(full & ~(W & ~(1 << v)))
        if F: W = F
    return W

def kforce(nb, n, k):
    full = (1 << n) - 1
    def chk(S):
        c = close_k(nb, S, k, full)
        return [] if c == full else [mask_clause(full & ~c), mask_clause(min_fort(full & ~c, lambda T: close_k(nb, T, k, full), full))]
    return lazy_min(n, [], chk)

def psd(nb, n):
    full = (1 << n) - 1
    def chk(S):
        c = close_psd(nb, S, full)
        return [] if c == full else [mask_clause(full & ~c), mask_clause(min_fort(full & ~c, lambda T: close_psd(nb, T, full), full))]
    return lazy_min(n, [], chk)

def closed_nbhd(nb, S):
    out = S
    for v in bits(S): out |= nb[v]
    return out

def power_dom(nb, n):
    full = (1 << n) - 1
    def chk(S):
        c = close_k(nb, closed_nbhd(nb, S), 1, full)
        if c == full: return []
        W = min_fort(full & ~c, lambda T: close_k(nb, T, 1, full), full)
        return [mask_clause(closed_nbhd(nb, full & ~c)), mask_clause(closed_nbhd(nb, W))]
    return lazy_min(n, [[v + 1 for v in range(n)]], chk)

def conn_zf(nb, n):
    full = (1 << n) - 1
    def chk(S):
        c = close_k(nb, S, 1, full); cuts = []
        if c != full: cuts += [mask_clause(full & ~c), mask_clause(min_fort(full & ~c, lambda T: close_k(nb, T, 1, full), full))]
        C = comps_of(nb, S)
        if len(C) > 1:
            for i, Ci in enumerate(C):
                bd = closed_nbhd(nb, Ci) & ~Ci; ci = bits(Ci)[0]
                for j, Cj in enumerate(C):
                    if i != j: cuts.append([-(ci + 1), -(bits(Cj)[0] + 1)] + mask_clause(bd))
        return cuts
    return lazy_min(n, [[v + 1 for v in range(n)]], chk)

def total_zf(nb, n):
    full = (1 << n) - 1
    static = [[-(v + 1)] + mask_clause(nb[v]) for v in range(n)] + [[v + 1 for v in range(n)]]
    def chk(S):
        c = close_k(nb, S, 1, full)
        return [] if c == full else [mask_clause(full & ~c), mask_clause(min_fort(full & ~c, lambda T: close_k(nb, T, 1, full), full))]
    return lazy_min(n, static, chk)

def outer_conn(nb, n):
    full = (1 << n) - 1
    static = [[v + 1] + mask_clause(nb[v]) for v in range(n)] + [[-(v + 1) for v in range(n)], [v + 1 for v in range(n)]]
    def chk(S):
        C = comps_of(nb, full & ~S)
        if len(C) <= 1: return []
        cuts = []
        for i, Ci in enumerate(C):
            bd = closed_nbhd(nb, Ci) & ~Ci; ci = bits(Ci)[0]
            for j, Cj in enumerate(C):
                if i != j: cuts.append([ci + 1, bits(Cj)[0] + 1] + [-(w + 1) for w in bits(bd)])
        return cuts
    return lazy_min(n, static, chk)

def well_split(nb, n):
    full = (1 << n) - 1
    for r in range(n + 1):
        lim = math.ceil((n - r) / 2)
        for T in itertools.combinations(range(n), r):
            S = sum(1 << v for v in T)
            if all(bin(C).count("1") <= lim for C in comps_of(nb, full & ~S)): return r

def burning(G, V):
    n = len(V); Dm = dict(nx.all_pairs_shortest_path_length(G)); ix = {v: i for i, v in enumerate(V)}
    T = max(1, nx.number_connected_components(G))
    while True:
        y = lambda c, t: t * n + c + 1; cl = []
        for u in V:
            cl.append([y(ix[c], t) for t in range(1, T + 1) for c in V if Dm[c].get(u, 10**9) <= T - t])
        for t in range(1, T + 1):
            cl += [[-y(a, t), -y(b, t)] for a in range(n) for b in range(a + 1, n)]
        if all(cl[:n]):
            with Cadical153(bootstrap_with=cl) as s:
                if s.solve(): return T
        T += 1

def clique_cover(G):
    Q = list(nx.find_cliques(G)); W = WCNF()
    for v in G: W.append([i + 1 for i, q in enumerate(Q) if v in q])
    for i in range(len(Q)): W.append([-(i + 1)], weight=1)
    with RC2(W) as r: r.compute(); return r.cost

def independence(G):
    V, x = B._vars(G); return len(G) - B._maxsat([[x[u], x[v]] for u, v in G.edges()], [(x[v], 1) for v in V])

# ---------- lazy invariant table ----------
class Inv:
    def __init__(self, G):
        self.G = G; self.V = list(G); self.n = len(G); self.nb = nbmasks(G, self.V); self.c = {}
    def __getitem__(self, k):
        if k not in self.c: self.c[k] = self.compute(k)
        return self.c[k]
    def __contains__(self, k): return True
    def keys(self): return []
    def compute(self, k):
        G, n, nb = self.G, self.n, self.nb
        if k in ("slater", "sub_total_domination_number", "annihilation_number", "residue"):
            d = D.deg_invariants([x for _, x in G.degree()]); self.c.update(d); return d[k]
        if k in ("spectral_radius", "second_largest_adjacency_eigenvalue", "smallest_adjacency_eigenvalue",
                 "zero_adjacency_eigenvalues_count", "largest_laplacian_eigenvalue", "algebraic_connectivity"):
            A = nx.to_numpy_array(G); ev = np.sort(np.linalg.eigvalsh(A)); L = np.diag(A.sum(1)) - A
            le = np.sort(np.linalg.eigvalsh(L))
            self.c.update(spectral_radius=ev[-1], second_largest_adjacency_eigenvalue=ev[-2], smallest_adjacency_eigenvalue=ev[0],
                          zero_adjacency_eigenvalues_count=int(sum(np.isclose(e, 0) for e in ev)),
                          largest_laplacian_eigenvalue=max(abs(le)), algebraic_connectivity=le[1])
            return self.c[k]
        if k in ("radius", "diameter", "triameter", "average_shortest_path_length"):
            Dm = dict(nx.all_pairs_shortest_path_length(G)); V = self.V
            ecc = [max(Dm[v].values()) for v in V]
            self.c.update(radius=min(ecc), diameter=max(ecc),
                          triameter=max((Dm[u][v] + Dm[v][w] + Dm[u][w] for u, v, w in itertools.combinations(V, 3)), default=0),
                          average_shortest_path_length=Fr(sum(Dm[u][v] for u in V for v in V), n * (n - 1)))
            return self.c[k]
        deg = [x for _, x in G.degree()]
        f = {
            "order": lambda: n, "size": lambda: G.number_of_edges(), "maximum_degree": lambda: max(deg),
            "minimum_degree": lambda: min(deg), "average_degree": lambda: Fr(sum(deg), n),
            "clique_number": lambda: max(len(c) for c in nx.find_cliques(G)), "chromatic_number": lambda: B.chromatic(G),
            "independence_number": lambda: independence(G), "vertex_cover_number": lambda: n - self["independence_number"],
            "matching_number": lambda: len(nx.max_weight_matching(G, maxcardinality=True)),
            "edge_cover_number": lambda: len(nx.min_edge_cover(G)),
            "min_maximal_matching_number": lambda: B.domination(nx.line_graph(G)),
            "domination_number": lambda: B.domination(G), "total_domination_number": lambda: B.total_domination(G),
            "independent_domination_number": lambda: B.independent_domination(G),
            "restrained_domination_number": lambda: B.restrained(G), "roman_domination_number": lambda: B.roman(G),
            "double_roman_domination_number": lambda: B.double_roman(G),
            "two_rainbow_domination_number": lambda: B.rainbow(G, 2), "three_rainbow_domination_number": lambda: B.rainbow(G, 3),
            "outer_connected_domination_number": lambda: outer_conn(nb, n),
            "zero_forcing_number": lambda: kforce(nb, n, 1), "two_forcing_number": lambda: kforce(nb, n, 2),
            "connected_zero_forcing_number": lambda: conn_zf(nb, n), "total_zero_forcing_number": lambda: total_zf(nb, n),
            "positive_semidefinite_zero_forcing_number": lambda: psd(nb, n), "power_domination_number": lambda: power_dom(nb, n),
            "well_splitting_number": lambda: well_split(nb, n), "burning_number": lambda: burning(G, self.V),
            "vertex_clique_cover_number": lambda: clique_cover(G),
            "harmonic_index": lambda: sum(Fr(2, G.degree(u) + G.degree(v)) for u, v in G.edges()),
        }
        return f[k]()

def validate(trials=400, seed=1):
    rnd = random.Random(seed); bad = 0; keys = None
    for t in range(trials):
        kind = t % 4; n = rnd.randint(4, 9)
        if kind == 0: G = nx.random_labeled_tree(n, seed=rnd.randint(0, 10**9)) if hasattr(nx, "random_labeled_tree") else nx.random_tree(n, seed=rnd.randint(0, 10**9))
        elif kind == 1: G = nx.random_regular_graph(3, 2 * rnd.randint(2, 5), seed=rnd.randint(0, 10**9))
        else: G = nx.gnp_random_graph(n, rnd.uniform(0.25, 0.7), seed=rnd.randint(0, 10**9))
        if not nx.is_connected(G): continue
        G = nx.convert_node_labels_to_integers(G)
        ref = B.brute(G); I = Inv(G); cnt = locals().get("cnt", 0) + 1
        ref.update(algebraic_connectivity=sorted(np.linalg.eigvalsh(nx.laplacian_matrix(G).toarray().astype(float)))[1])
        for k, v in ref.items():
            w = I[k]
            if (abs(float(v) - float(w)) > 1e-7) if isinstance(v, float) or isinstance(w, float) else v != w:
                bad += 1; print("MISMATCH", k, v, w, nx.to_graph6_bytes(G, header=False))
    print("graphs checked:", cnt, "invariants each:", len(ref), "validation mismatches:", bad)

if __name__ == "__main__":
    if "--validate" in sys.argv: validate(int(sys.argv[2]) if len(sys.argv) > 2 else 400)
