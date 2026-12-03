"""gc_brute.py - exact brute-force implementations of the GraphCalc invariants (definitions as in
RandyRDavila/GraphCalc main), for SMALL graphs only.  Used to validate the closed forms in degenerate.py."""
import itertools, math
from fractions import Fraction as Fr
import networkx as nx, numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF, IDPool

def _maxsat(hard, soft):
    W = WCNF()
    for c in hard: W.append(c)
    for l, w in soft: W.append([-l], weight=w)
    with RC2(W) as r: r.compute(); return r.cost

def _vars(G):
    V = list(G); return V, {v: i + 1 for i, v in enumerate(V)}

def domination(G):
    V, x = _vars(G); return _maxsat([[x[v]] + [x[u] for u in G[v]] for v in V], [(x[v], 1) for v in V])
def total_domination(G):
    V, x = _vars(G); return _maxsat([[x[u] for u in G[v]] for v in V], [(x[v], 1) for v in V])
def independent_domination(G):
    V, x = _vars(G); h = [[x[v]] + [x[u] for u in G[v]] for v in V] + [[-x[u], -x[v]] for u, v in G.edges()]
    return _maxsat(h, [(x[v], 1) for v in V])
def restrained(G):
    V, x = _vars(G); h = [[x[v]] + [x[u] for u in G[v]] for v in V] + [[x[v]] + [-x[u] for u in G[v]] for v in V]
    return _maxsat(h, [(x[v], 1) for v in V])
def roman(G):
    p = IDPool(); V = list(G); a = {v: p.id(("1", v)) for v in V}; b = {v: p.id(("2", v)) for v in V}
    h = [[-a[v], -b[v]] for v in V] + [[a[v], b[v]] + [b[u] for u in G[v]] for v in V]
    return _maxsat(h, [(a[v], 1) for v in V] + [(b[v], 2) for v in V])
def double_roman(G):
    p = IDPool(); V = list(G); x = {(v, k): p.id((k, v)) for v in V for k in (1, 2, 3)}; h = []
    for v in V:
        h += [[-x[v, i], -x[v, j]] for i, j in ((1, 2), (1, 3), (2, 3))]
        N = list(G[v]); t = []
        for u, w in itertools.combinations(N, 2):
            y = p.id(("t", v, u, w)); t.append(y); h += [[-y, x[u, 2]], [-y, x[w, 2]]]
        h.append([x[v, 1], x[v, 2], x[v, 3]] + [x[u, 3] for u in N] + t)          # f(v)=0
        h.append([-x[v, 1]] + [x[u, 2] for u in N] + [x[u, 3] for u in N])          # f(v)=1
    return _maxsat(h, [(x[v, k], k) for v in V for k in (1, 2, 3)])
def rainbow(G, k):
    """GraphCalc variant: a coloured vertex gets ONE colour; uncoloured v needs every colour in N(v)."""
    p = IDPool(); V = list(G); f = {(v, i): p.id((v, i)) for v in V for i in range(k)}; h = []
    for v in V:
        h += [[-f[v, i], -f[v, j]] for i, j in itertools.combinations(range(k), 2)]
        for i in range(k): h.append([f[v, j] for j in range(k)] + [f[u, i] for u in G[v]])
    return _maxsat(h, [(f[v, i], 1) for v in V for i in range(k)])

def _close(G, S, k):
    S = set(S)
    while True:
        add = set()
        for v in S:
            un = [u for u in G[v] if u not in S]
            if 1 <= len(un) <= k: add |= set(un)
        if not add: return S
        S |= add
def _psd_close(G, S):
    B = set(S)
    while True:
        W = [v for v in G if v not in B]; new = set()
        for C in nx.connected_components(G.subgraph(W)):
            for v in B:
                nb = [u for u in G[v] if u in C]
                if len(nb) == 1: new.add(nb[0])
        if not new: return B
        B |= new
def _min_subset(G, ok, start=0):
    V = list(G)
    for r in range(start, len(V) + 1):
        for S in itertools.combinations(V, r):
            if ok(S): return r
    return None
def k_forcing(G, k): return _min_subset(G, lambda S: len(_close(G, S, k)) == len(G))
def connected_zf(G):
    if not nx.is_connected(G): return None
    return _min_subset(G, lambda S: len(_close(G, S, 1)) == len(G) and nx.is_connected(G.subgraph(S)), 1)
def total_zf(G):
    return _min_subset(G, lambda S: len(_close(G, S, 1)) == len(G) and all(any(u in S for u in G[v]) for v in S), 2)
def psd_zf(G): return _min_subset(G, lambda S: len(_psd_close(G, S)) == len(G))
def power_domination(G):
    return _min_subset(G, lambda S: len(_close(G, set(S) | {u for v in S for u in G[v]}, 1)) == len(G), 1)
def well_splitting(G):
    n = len(G)
    def ok(S):
        H = G.subgraph([v for v in G if v not in S]); lim = math.ceil((n - len(S)) / 2)
        return all(len(C) <= lim for C in nx.connected_components(H))
    return _min_subset(G, ok)
def outer_connected(G):
    def ok(S):
        R = [v for v in G if v not in S]
        if not R: raise ValueError("empty complement")
        return all(v in S or any(u in S for u in G[v]) for v in G) and nx.is_connected(G.subgraph(R))
    return _min_subset(G, ok, 1)
def burning(G):
    D = dict(nx.all_pairs_shortest_path_length(G)); V = list(G)
    lb = max(1, nx.number_connected_components(G))
    for T in range(lb, len(V) + 1):
        # centres c_1..c_T (repeats allowed), c_t covers radius T - t
        def rec(t, unc):
            if not unc: return True
            if t > T: return False
            r = T - t
            return any(rec(t + 1, unc - {u for u in unc if D[c].get(u, 10**9) <= r}) for c in V)
        if rec(1, frozenset(V)): return T
def chromatic(G):
    from pysat.solvers import Cadical153
    V = list(G); ix = {v: i for i, v in enumerate(V)}; k = 1
    while True:
        x = lambda v, c: ix[v] * k + c + 1
        cl = [[x(v, c) for c in range(k)] for v in V] + [[-x(u, c), -x(v, c)] for u, v in G.edges() for c in range(k)]
        with Cadical153(bootstrap_with=cl) as s:
            if s.solve(): return k
        k += 1
def vertex_clique_cover(G): return chromatic(nx.complement(G))
def triameter(G):
    if len(G) < 3: return 0
    D = dict(nx.all_pairs_shortest_path_length(G))
    return max(D[u][v] + D[v][w] + D[u][w] for u, v, w in itertools.combinations(G, 3))

def brute(G):
    n = len(G); A = nx.to_numpy_array(G); ev = sorted(np.linalg.eigvalsh(A)); L = np.diag(A.sum(1)) - A
    D = dict(nx.all_pairs_shortest_path_length(G)); deg = [d for _, d in G.degree()]
    return {
        "order": n, "size": G.number_of_edges(), "maximum_degree": max(deg), "minimum_degree": min(deg),
        "average_degree": Fr(sum(deg), n),
        "clique_number": max(len(c) for c in nx.find_cliques(G)), "chromatic_number": chromatic(G),
        "independence_number": max(len(c) for c in nx.find_cliques(nx.complement(G))),
        "vertex_cover_number": n - max(len(c) for c in nx.find_cliques(nx.complement(G))),
        "matching_number": len(nx.max_weight_matching(G, maxcardinality=True)),
        "edge_cover_number": len(nx.min_edge_cover(G)),
        "min_maximal_matching_number": domination(nx.line_graph(G)),
        "domination_number": domination(G), "total_domination_number": total_domination(G),
        "independent_domination_number": independent_domination(G), "restrained_domination_number": restrained(G),
        "roman_domination_number": roman(G), "double_roman_domination_number": double_roman(G),
        "two_rainbow_domination_number": rainbow(G, 2), "three_rainbow_domination_number": rainbow(G, 3),
        "outer_connected_domination_number": outer_connected(G),
        "zero_forcing_number": k_forcing(G, 1), "two_forcing_number": k_forcing(G, 2),
        "connected_zero_forcing_number": connected_zf(G), "total_zero_forcing_number": total_zf(G),
        "positive_semidefinite_zero_forcing_number": psd_zf(G), "power_domination_number": power_domination(G),
        "well_splitting_number": well_splitting(G), "burning_number": burning(G),
        "vertex_clique_cover_number": vertex_clique_cover(G),
        "radius": nx.radius(G), "diameter": nx.diameter(G), "triameter": triameter(G),
        "average_shortest_path_length": Fr(sum(D[u][v] for u in G for v in G), n * (n - 1)),
        "harmonic_index": sum(Fr(2, G.degree(u) + G.degree(v)) for u, v in G.edges()),
        "spectral_radius": ev[-1], "second_largest_adjacency_eigenvalue": ev[-2], "smallest_adjacency_eigenvalue": ev[0],
        "largest_laplacian_eigenvalue": max(abs(np.linalg.eigvalsh(L))),
        "zero_adjacency_eigenvalues_count": int(sum(np.isclose(e, 0) for e in ev)),
    }
