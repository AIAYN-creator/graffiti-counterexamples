"""verify_rev.py - independent re-check of every refutation found by rev.py.

For each witness graph the invariants in the hypothesis are recomputed from the GraphCalc definitions in gc_brute.py
(no closed forms):
  * MaxSAT / SAT for domination-type numbers, independence, min maximal matching (domination of the line graph);
  * BFS / numpy for distances, spectra; degenerate.deg_invariants for degree-sequence invariants;
  * forcing-type numbers (k-forcing, connected/total ZF, PSD ZF, power domination, well-splitting, outer-connected)
    by exhaustive search over blue sets *up to automorphism*: on K_n and K_{a,b} the property depends only on
    (|S ∩ A|, |S ∩ B|) because Sym(A) × Sym(B) acts on the graph; on P_n / C_n by gc_brute's own search
    (outer-connected via the complement, which must be a connected arc);
  * burning on P_n / C_n: lower bound  k rounds cover <= sum (2i+1) = k^2  vertices, upper bound by an explicit
    cover checked with BFS distances; on K_{a,b} by gc_brute.burning.
Class literals of the conclusion are recomputed with networkx.
"""
import json, re, math, sys, itertools
from fractions import Fraction as Fr
import networkx as nx, numpy as np
import gc_brute as B, degenerate as D

def build(w):
    p = w.split("_")
    if p[0] == "P": return nx.path_graph(int(p[1])), ("P", int(p[1]))
    if p[0] == "C": return nx.cycle_graph(int(p[1])), ("C", int(p[1]))
    if p[0] == "K": return nx.complete_graph(int(p[1])), ("K", int(p[1]))
    a, b = int(p[1]), int(p[2]); return nx.complete_bipartite_graph(a, b), ("Kab", a, b)

# ---------- symmetry-reduced searches ----------
def reps(G, kind):
    """(size, representative blue set) for every orbit of subsets under the automorphism group used."""
    if kind[0] == "K":
        n = kind[1]
        for r in range(n + 1): yield r, set(range(r))
    else:
        a, b = kind[1], kind[2]
        for p in range(a + 1):
            for q in range(b + 1): yield p + q, set(range(p)) | set(range(a, a + q))

def min_sym(G, kind, ok):
    return min(s for s, S in reps(G, kind) if ok(S))

def props(G):
    n = len(G)
    def zf(k): return lambda S: len(B._close(G, S, k)) == n
    def czf(S): return len(S) >= 1 and zf(1)(S) and nx.is_connected(G.subgraph(S))
    def tzf(S): return len(S) >= 2 and zf(1)(S) and all(any(u in S for u in G[v]) for v in S)
    def psd(S): return len(B._psd_close(G, S)) == n
    def pd(S): return len(S) >= 1 and len(B._close(G, set(S) | {u for v in S for u in G[v]}, 1)) == n
    def ws(S):
        H = G.subgraph([v for v in G if v not in S]); lim = math.ceil((n - len(S)) / 2)
        return all(len(C) <= lim for C in nx.connected_components(H))
    def ocd(S):
        R = [v for v in G if v not in S]
        return len(S) >= 1 and R and all(v in S or any(u in S for u in G[v]) for v in G) and nx.is_connected(G.subgraph(R))
    return dict(zero_forcing_number=zf(1), two_forcing_number=zf(2), connected_zero_forcing_number=czf,
                total_zero_forcing_number=tzf, positive_semidefinite_zero_forcing_number=psd,
                power_domination_number=pd, well_splitting_number=ws, outer_connected_domination_number=ocd)

def burning_path_cycle(G, kind):
    n = kind[1]; k = math.isqrt(n); k += (k * k < n)       # lower bound: k rounds burn <= k^2 vertices
    # explicit cover with radii k-1, ..., 0 laid out consecutively along 0, 1, ..., n-1
    centres, pos = [], 0
    for r in range(k - 1, -1, -1):
        c = min(pos + r, n - 1); centres.append((c, r)); pos += 2 * r + 1
    balls = [set(nx.single_source_shortest_path_length(G, c, cutoff=r)) for c, r in centres]
    assert set().union(*balls) == set(G), "cover failed"      # radii k-1..0 cover V  =>  burning <= k
    return k

def outer_connected_pc(G, kind):
    """P_n / C_n: the complement R must be a nonempty connected set = an interval/arc; enumerate all arcs."""
    n = kind[1]; best = None
    arcs = ([set(range(i, j + 1)) for i in range(n) for j in range(i, n)] if kind[0] == "P" else
            [set((i + t) % n for t in range(l)) for i in range(n) for l in range(1, n)])
    for R in arcs:
        S = set(G) - R
        if S and all(v in S or any(u in S for u in G[v]) for v in G):
            best = len(S) if best is None else min(best, len(S))
    return best

def maxsat_independence(G):
    V, x = B._vars(G)
    return len(G) - B._maxsat([[x[u], x[v]] for u, v in G.edges()], [(x[v], 1) for v in V])   # n - vertex cover

def invariant(G, kind, name, cache):
    if name in cache: return cache[name]
    n = len(G); deg = [d for _, d in G.degree()]
    if name in ("slater", "sub_total_domination_number", "annihilation_number", "residue"):
        v = D.deg_invariants(deg)[name]
    elif name == "order": v = n
    elif name == "size": v = G.number_of_edges()
    elif name == "maximum_degree": v = max(deg)
    elif name == "minimum_degree": v = min(deg)
    elif name == "average_degree": v = Fr(sum(deg), n)
    elif name == "clique_number": v = max(len(c) for c in nx.find_cliques(G))
    elif name == "independence_number": v = maxsat_independence(G)
    elif name == "vertex_cover_number": v = n - invariant(G, kind, "independence_number", cache)
    elif name == "matching_number": v = len(nx.max_weight_matching(G, maxcardinality=True))
    elif name == "edge_cover_number": v = len(nx.min_edge_cover(G))
    elif name == "min_maximal_matching_number": v = B.domination(nx.line_graph(G))
    elif name == "vertex_clique_cover_number":
        if kind[0] == "K": v = 1
        elif sum(nx.triangles(G).values()) == 0: v = n - invariant(G, kind, "matching_number", cache)  # cliques = edges/vertices
        else: v = B.vertex_clique_cover(G)
    elif name == "domination_number": v = B.domination(G)
    elif name == "independent_domination_number": v = B.independent_domination(G)
    elif name == "restrained_domination_number": v = B.restrained(G)
    elif name == "double_roman_domination_number": v = B.double_roman(G)
    elif name == "two_rainbow_domination_number": v = B.rainbow(G, 2)
    elif name == "three_rainbow_domination_number": v = B.rainbow(G, 3)
    elif name == "diameter": v = nx.diameter(G)
    elif name == "harmonic_index": v = sum(Fr(2, G.degree(u) + G.degree(w)) for u, w in G.edges())
    elif name in ("spectral_radius", "smallest_adjacency_eigenvalue", "zero_adjacency_eigenvalues_count"):
        ev = np.linalg.eigvalsh(nx.to_numpy_array(G))
        v = {"spectral_radius": ev[-1], "smallest_adjacency_eigenvalue": ev[0],
             "zero_adjacency_eigenvalues_count": int(sum(np.isclose(e, 0) for e in ev))}[name]
    elif name == "algebraic_connectivity":
        v = sorted(np.linalg.eigvalsh(nx.laplacian_matrix(G).toarray().astype(float)))[1]
    elif name == "burning_number":
        v = burning_path_cycle(G, kind) if kind[0] in ("P", "C") else B.burning(G)
    elif name in props(G):
        if kind[0] in ("K", "Kab"): v = min_sym(G, kind, props(G)[name])
        elif name == "outer_connected_domination_number": v = outer_connected_pc(G, kind)
        else: v = B._min_subset(G, props(G)[name])
    else: raise KeyError(name)
    cache[name] = v; return v

def is_cograph(G):
    if len(G) <= 1: return True
    if not nx.is_connected(G): return all(is_cograph(G.subgraph(c).copy()) for c in nx.connected_components(G))
    H = nx.complement(G)
    if nx.is_connected(H): return False
    return all(is_cograph(H.subgraph(c).copy()) for c in nx.connected_components(H))

def cls(G, name):
    deg = [d for _, d in G.degree()]
    if name == "cubic": return all(d == 3 for d in deg)
    if name == "subcubic": return max(deg) <= 3
    if name == "regular": return len(set(deg)) == 1
    if name == "planar": return nx.check_planarity(G)[0]
    if name == "tree": return nx.is_tree(G)
    if name == "connected": return nx.is_connected(G)
    if name == "bipartite": return nx.is_bipartite(G)
    if name == "eulerian": return nx.is_eulerian(G)
    if name == "chordal": return nx.is_chordal(G)
    if name == "triangle_free": return sum(nx.triangles(G).values()) == 0
    if name == "K_4_free": return max(len(c) for c in nx.find_cliques(G)) <= 3
    if name == "claw_free":
        return not any(not G.has_edge(x, y) and not G.has_edge(x, z) and not G.has_edge(y, z)
                       for v in G for x, y, z in itertools.combinations(G[v], 3))
    if name == "cograph": return is_cograph(G)
    if name == "nontrivial": return len(G) >= 2
    raise KeyError(name)

def main():
    R = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "rev_20000.json", encoding="utf-8"))
    ref = [x for x in R if x["verdict"] == "refuted"]; caches = {}; ok = 0; out = []
    if len(sys.argv) > 2:      # resume: skip ids already verified OK in a previous log
        done = {l.split()[1] for l in open(sys.argv[2], encoding="utf-8") if l.startswith("OK")}
        ok = len(done); ref = [x for x in ref if x["id"] not in done]
    for x in sorted(ref, key=lambda x: x["n"]):
        h, c = x["statement"].split("⇒", 1)
        h = h.strip()[1:-1]; _, lhs, r, rhs = D.parse("(nontrivial) ⇒ " + h)
        G, kind = build(x["witness"]); cache = caches.setdefault(x["witness"], {})
        names = set(re.findall(r"[a-z_][a-z_0-9]+", h))
        vals = {k: invariant(G, kind, k, cache) for k in names}
        m = D.margin(vals, lhs, r, rhs)
        lits = [(t.strip().lstrip("¬"), t.strip().startswith("¬")) for t in c.split("&")]
        concl = all((not cls(G, t)) if neg else cls(G, t) for t, neg in lits)
        good = m is not None and m >= 0 and not concl; ok += good
        out.append(dict(x, values={k: str(v) for k, v in vals.items()}, hyp_margin=float(m), verified=bool(good)))
        print(("OK  " if good else "FAIL"), x["id"], x["witness"], {k: str(v) for k, v in vals.items()}, flush=True)
    print(f"verified {ok}/{len(ref)}")
    json.dump(out, open("rev_verified.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)

if __name__ == "__main__":
    main()
