import ast, math, sys, networkx as nx
SRC = r"C:\Users\Usuario\.gemini\antigravity\scratch\graffiti-counterexamples\search\agf_sweep_roman.py"
tree = ast.parse(open(SRC, encoding="utf-8").read())
fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "gen_roman_outer_killers")
ns = {"nx": nx, "math": math}; exec(compile(ast.Module([fn], []), SRC, "exec"), ns)   # only the gallery function
import gc_brute as B
bad = 0
for name, G, ov in ns["gen_roman_outer_killers"]():
    n = len(G); got = {}
    for k, v in ov.items():
        if isinstance(v, float) and math.isnan(v): continue
        if k == "domination_number": c = B.domination(G)
        elif k == "roman_domination_number": c = B.roman(G)
        elif k == "double_roman_domination_number": c = B.double_roman(G)
        elif k == "chromatic_number":
            lo = max(len(q) for q in nx.find_cliques(G)); hi = 1 + max(nx.greedy_color(G, "DSATUR").values())
            c = lo if lo == hi else B.chromatic(G)
        elif k == "min_maximal_matching_number": c = B.domination(nx.line_graph(G))
        elif k == "outer_connected_domination_number":
            if n > 16: got[k] = "skip"; continue
            c = B.outer_connected(G)
        else: continue
        got[k] = c
        if c != v: bad += 1; print(f"MISMATCH {name} {k}: hard-coded {v} vs exact {c}", flush=True)
    print(name, n, got, flush=True)
print("mismatches:", bad)
