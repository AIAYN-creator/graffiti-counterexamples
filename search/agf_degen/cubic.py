import json, networkx as nx, numpy as np
from fractions import Fraction as Fr
import gc_brute as B
from degenerate import deg_invariants
def safe(G):
    n = len(G); A = nx.to_numpy_array(G); ev = sorted(np.linalg.eigvalsh(A)); L = np.diag(A.sum(1)) - A; deg = [d for _, d in G.degree()]
    con = nx.is_connected(G)
    D = dict(nx.all_pairs_shortest_path_length(G)) if con else None
    f = {
        "order": lambda: n, "size": lambda: G.number_of_edges(), "maximum_degree": lambda: max(deg), "minimum_degree": lambda: min(deg),
        "average_degree": lambda: Fr(sum(deg), n), "clique_number": lambda: max(len(c) for c in nx.find_cliques(G)),
        "chromatic_number": lambda: B.chromatic(G), "independence_number": lambda: max(len(c) for c in nx.find_cliques(nx.complement(G))),
        "vertex_cover_number": lambda: n - max(len(c) for c in nx.find_cliques(nx.complement(G))),
        "matching_number": lambda: len(nx.max_weight_matching(G, maxcardinality=True)), "edge_cover_number": lambda: len(nx.min_edge_cover(G)),
        "min_maximal_matching_number": lambda: B.domination(nx.line_graph(G)), "domination_number": lambda: B.domination(G),
        "total_domination_number": lambda: B.total_domination(G), "independent_domination_number": lambda: B.independent_domination(G),
        "restrained_domination_number": lambda: B.restrained(G), "roman_domination_number": lambda: B.roman(G),
        "double_roman_domination_number": lambda: B.double_roman(G), "two_rainbow_domination_number": lambda: B.rainbow(G, 2),
        "three_rainbow_domination_number": lambda: B.rainbow(G, 3), "outer_connected_domination_number": lambda: B.outer_connected(G),
        "zero_forcing_number": lambda: B.k_forcing(G, 1), "two_forcing_number": lambda: B.k_forcing(G, 2),
        "connected_zero_forcing_number": lambda: B.connected_zf(G), "total_zero_forcing_number": lambda: B.total_zf(G),
        "positive_semidefinite_zero_forcing_number": lambda: B.psd_zf(G), "power_domination_number": lambda: B.power_domination(G),
        "well_splitting_number": lambda: B.well_splitting(G), "burning_number": lambda: B.burning(G),
        "vertex_clique_cover_number": lambda: B.vertex_clique_cover(G), "radius": lambda: nx.radius(G), "diameter": lambda: nx.diameter(G),
        "triameter": lambda: B.triameter(G) if con else None,
        "average_shortest_path_length": lambda: Fr(sum(D[u][v] for u in G for v in G), n * (n - 1)) if con else None,
        "harmonic_index": lambda: sum(Fr(2, G.degree(u) + G.degree(v)) for u, v in G.edges()),
        "spectral_radius": lambda: ev[-1], "second_largest_adjacency_eigenvalue": lambda: ev[-2], "smallest_adjacency_eigenvalue": lambda: ev[0],
        "largest_laplacian_eigenvalue": lambda: max(abs(np.linalg.eigvalsh(L))),
        "zero_adjacency_eigenvalues_count": lambda: int(sum(np.isclose(e, 0) for e in ev))}
    out = {}
    for k, fn in f.items():
        try: v = fn()
        except Exception: v = None
        out[k] = v
    out.update(deg_invariants(deg)); return out
K4, K33 = nx.complete_graph(4), nx.complete_bipartite_graph(3, 3)
U = lambda *gs: nx.disjoint_union_all(gs)
G = {"K4": K4, "K33": K33, "2K4": U(K4, K4), "K4+K33": U(K4, K33), "2K33": U(K33, K33), "3K4": U(K4, K4, K4)}
res = {}
for name, g in G.items():
    v = safe(g); res[name] = {k: (str(x) if isinstance(x, Fr) else (float(x) if x is not None else None)) for k, x in v.items()}; print(name, "done", flush=True)
json.dump(res, open("cubic_cographs_raw.json", "w"), indent=1)
