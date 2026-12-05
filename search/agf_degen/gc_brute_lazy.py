"""gc_brute_lazy.py - the gc_brute.brute() table, evaluated lazily: each invariant is computed (with exactly the
same gc_brute code) only when it is looked up, so a check needs only the invariants its statement mentions."""
import numpy as np, networkx as nx
from fractions import Fraction as Fr
import gc_brute as B

def table(G):
    n = len(G)
    def ev(): return sorted(np.linalg.eigvalsh(nx.to_numpy_array(G)))
    def lap():
        A = nx.to_numpy_array(G); return max(abs(np.linalg.eigvalsh(np.diag(A.sum(1)) - A)))
    def aspl():
        D = dict(nx.all_pairs_shortest_path_length(G)); return Fr(sum(D[u][v] for u in G for v in G), n * (n - 1))
    deg = lambda: [d for _, d in G.degree()]
    alpha = lambda: max(len(c) for c in nx.find_cliques(nx.complement(G)))
    return {
        "order": lambda: n, "size": lambda: G.number_of_edges(), "maximum_degree": lambda: max(deg()),
        "minimum_degree": lambda: min(deg()), "average_degree": lambda: Fr(sum(deg()), n),
        "clique_number": lambda: max(len(c) for c in nx.find_cliques(G)), "chromatic_number": lambda: B.chromatic(G),
        "independence_number": alpha, "vertex_cover_number": lambda: n - alpha(),
        "matching_number": lambda: len(nx.max_weight_matching(G, maxcardinality=True)),
        "edge_cover_number": lambda: len(nx.min_edge_cover(G)),
        "min_maximal_matching_number": lambda: B.domination(nx.line_graph(G)),
        "domination_number": lambda: B.domination(G), "total_domination_number": lambda: B.total_domination(G),
        "independent_domination_number": lambda: B.independent_domination(G),
        "restrained_domination_number": lambda: B.restrained(G), "roman_domination_number": lambda: B.roman(G),
        "double_roman_domination_number": lambda: B.double_roman(G),
        "two_rainbow_domination_number": lambda: B.rainbow(G, 2), "three_rainbow_domination_number": lambda: B.rainbow(G, 3),
        "outer_connected_domination_number": lambda: B.outer_connected(G),
        "zero_forcing_number": lambda: B.k_forcing(G, 1), "two_forcing_number": lambda: B.k_forcing(G, 2),
        "connected_zero_forcing_number": lambda: B.connected_zf(G), "total_zero_forcing_number": lambda: B.total_zf(G),
        "positive_semidefinite_zero_forcing_number": lambda: B.psd_zf(G),
        "power_domination_number": lambda: B.power_domination(G), "well_splitting_number": lambda: B.well_splitting(G),
        "burning_number": lambda: B.burning(G), "vertex_clique_cover_number": lambda: B.vertex_clique_cover(G),
        "radius": lambda: nx.radius(G), "diameter": lambda: nx.diameter(G), "triameter": lambda: B.triameter(G),
        "average_shortest_path_length": aspl,
        "harmonic_index": lambda: sum(Fr(2, G.degree(u) + G.degree(v)) for u, v in G.edges()),
        "spectral_radius": lambda: ev()[-1], "second_largest_adjacency_eigenvalue": lambda: ev()[-2],
        "smallest_adjacency_eigenvalue": lambda: ev()[0], "largest_laplacian_eigenvalue": lap,
        "zero_adjacency_eigenvalues_count": lambda: int(sum(np.isclose(e, 0) for e in ev())),
    }

class Lazy(dict):
    def __init__(self, G, extra):
        super().__init__(extra); self.t = table(G)
    def __missing__(self, k):
        if k not in self.t: raise KeyError(k)
        v = self.t[k](); self[k] = v; return v
