import networkx as nx, sys, json
from gc_brute import brute
fam = {"star": (lambda n: nx.star_graph(n-1), range(2, 11)), "path": (lambda n: nx.path_graph(n), range(2, 12)),
       "cycle": (lambda n: nx.cycle_graph(n), range(3, 14))}
out = {}
for f, (g, R) in fam.items():
    out[f] = {}
    for n in R:
        b = brute(g(n)); out[f][n] = {k: (float(v) if v is not None else None) for k, v in b.items()}
        print(f, n, flush=True)
json.dump(out, open("brute_tab.json", "w"))
