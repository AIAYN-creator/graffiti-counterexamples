"""validate_candidate.py - check a JSON produced by yblock_anneal (or any (r,B_{r-1}) formula) as a TXG-2020
counterexample candidate. Needs: python-sat (pysat), networkx, numpy.

  python validate_candidate.py FILE.json [--full] [--dimacs]
"""
import sys, json, time
from collections import Counter
import networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool, CNF


def fail(msg):
    print("FAIL:", msg)
    sys.exit(1)


def solve(cls):
    with Cadical153(bootstrap_with=cls) as s:
        return s.solve()


def is_B(cl, K, r):
    occ = Counter(l for c in cl for l in c)
    if any(len(c) != r or len({abs(l) for l in c}) != r for c in cl):
        return "clause size / repeated variable"
    if any(abs(l) < 1 or abs(l) > K for c in cl for l in c):
        return "variable index out of range"
    bad = [j for j in range(1, K + 1) if occ[j] != r - 1 or occ[-j] != r - 1]
    return f"literal counts wrong for vars {bad[:10]}" if bad else None


def sat_count(cl, k):
    import numpy as np
    A = np.arange(1 << k, dtype=np.uint32)
    alive = np.ones(1 << k, dtype=bool)
    for c in cl:
        sat_c = np.zeros(1 << k, dtype=bool)
        for l in c:
            bit = ((A >> (abs(l) - 1)) & 1).astype(bool)
            sat_c |= bit if l > 0 else ~bit
        alive &= sat_c
    return int(alive.sum())


def graph(cl, K):
    G = nx.Graph()
    for j in range(1, K + 1):
        G.add_edge(("m", j, 0), ("m", j, 1))
    for a, c in enumerate(cl):
        for l in c:
            G.add_edge(("u", a), ("m", abs(l), int(l > 0)))
    return G


def crit(cl, K):
    """True iff i(G) <= K via the U-blocking lemma."""
    pool = IDPool()
    P = lambda j: pool.id(("p", j))
    Q = lambda j: pool.id(("q", j))
    F = lambda c: pool.id(("f", c))
    B = lambda j: pool.id(("b", j))
    cls = []
    lit = lambda l: P(abs(l)) if l > 0 else Q(abs(l))
    for j in range(1, K + 1):
        cls += [[-P(j), -Q(j)], [B(j), P(j), Q(j)], [-B(j), -P(j)], [-B(j), -Q(j)]]
    for c, C in enumerate(cl):
        cls.append([F(c)] + [lit(l) for l in C])
        for l in C:
            cls.append([-F(c), -lit(l)])
    for j in range(1, K + 1):
        for sg in (1, -1):
            cls.append([-B(j)] + [F(c) for c, C in enumerate(cl) if sg * j in C])
    lits = [F(c) for c in range(len(cl))] + [-B(j) for j in range(1, K + 1)]
    cls += CardEnc.atmost(lits, bound=K, vpool=pool, encoding=EncType.seqcounter).clauses
    return solve(cls)


def ids_le_cnf(G, k):
    V = sorted(G, key=str)
    ix = {v: i + 1 for i, v in enumerate(V)}
    pool = IDPool(start_from=len(V) + 1)
    cls = [[-ix[u], -ix[v]] for u, v in G.edges()] + [[ix[v]] + [ix[u] for u in G[v]] for v in V]
    cls += CardEnc.atmost(list(ix.values()), bound=k, vpool=pool, encoding=EncType.seqcounter).clauses
    return cls, ix


def mu_le(G, k):
    E = list(G.edges())
    ei = {e: i + 1 for i, e in enumerate(E)}
    inc = {v: [] for v in G}
    for e in E:
        inc[e[0]].append(ei[e])
        inc[e[1]].append(ei[e])
    pool = IDPool(start_from=len(E) + 1)
    cls = []
    for v in G:
        cls += CardEnc.atmost(inc[v], 1, vpool=pool, encoding=EncType.pairwise).clauses
    for e in E:
        cls.append(sorted(set([ei[e]] + inc[e[0]] + inc[e[1]])))
    cls += CardEnc.atmost(list(ei.values()), k, vpool=pool, encoding=EncType.seqcounter).clauses
    return solve(cls)


def main():
    path = sys.argv[1]
    full = "--full" in sys.argv
    dimacs = "--dimacs" in sys.argv
    d = json.load(open(path))
    r = d.get("r", 4)
    K = d["K_G"]
    Gc = [list(c) for c in d["G_clauses"]]
    print(f"file={path}  r={r}  K_G={K}  clauses={len(Gc)}")
    e = is_B(Gc, K, r)
    if e:
        fail(f"not an (r,B_{{r-1}}) formula: {e}")
    if len(Gc) * r != 2 * (r - 1) * K:
        fail("clause count != 2(r-1)K/r")
    print(f"[1] ({r},B{r-1}) structure OK")
    Fc = d.get("F_clauses")
    kF = d.get("k_F")
    if Fc is not None and kF is not None and kF <= 24 and "sat_count_F" in d:
        t = time.time()
        sc = sat_count(Fc, kF)
        if sc != d["sat_count_F"]:
            fail(f"#SAT(F) recount {sc} != reported {d['sat_count_F']}")
        print(f"[2] #SAT(F) = {sc} matches C++ counter ({time.time()-t:.1f}s)")
    if solve(Gc):
        fail("G is SATISFIABLE -> not a candidate (the transversal gives i <= K)")
    if Fc is not None and solve([list(c) for c in Fc]):
        fail("F satisfiable but G unsat?! expansion bug")
    print("[3] G UNSAT (CaDiCaL)" + (" and F UNSAT" if Fc is not None else ""))
    G = graph(Gc, K)
    n = G.number_of_nodes()
    degs = {deg for _, deg in G.degree()}
    if degs != {r}:
        fail(f"graph not {r}-regular: degrees {degs}")
    if not nx.is_connected(G):
        fail(f"graph disconnected ({nx.number_connected_components(G)} components): run G2 splice")
    print(f"[4] graph: n={n}, m={G.number_of_edges()}, {r}-regular, connected")
    t = time.time()
    if crit(Gc, K):
        fail("lemma: a partial assignment uses U-vertices -> i(G) <= K")
    print(f"[5] lemma (U-blocking) holds: i(G) > K = {K}   ({time.time()-t:.1f}s)")
    M = [(("m", j, 0), ("m", j, 1)) for j in range(1, K + 1)]
    covered = {v for edge in M for v in edge}
    if any(u not in covered and v not in covered for u, v in G.edges()):
        fail("M is not maximal")
    print(f"[6] mu*(G) <= {K} (M maximal); counting bound gives mu* >= r n/(2(2r-1)) = {r*n/(2*(2*r-1)):.2f}")
    if full:
        t = time.time()
        x = mu_le(G, K - 1)
        print(f"    mu* <= {K-1}: {'SAT (!!)' if x else 'UNSAT'} ({time.time()-t:.1f}s)")
        if x:
            fail("mu* < K")
        cls, _ = ids_le_cnf(G, K)
        t = time.time()
        y = solve(cls)
        print(f"[7] direct: independent dominating set of size <= {K}: {'SAT (!!)' if y else 'UNSAT'} ({time.time()-t:.1f}s)")
        if y:
            fail("direct check found i(G) <= K (lemma encoding disagrees!)")
    if dimacs:
        cls, ix = ids_le_cnf(G, K)
        out = path.rsplit(".", 1)[0] + f".ids_le_{K}.cnf"
        CNF(from_clauses=cls).to_file(out)
        print(f"    DIMACS for LRAT certification -> {out}")
    print(f"COUNTEREXAMPLE CANDIDATE CONFIRMED: connected {r}-regular graph, n={n}, mu*={K} < i(G) (i >= {K+1})")
    print("graph6:", nx.to_graph6_bytes(nx.convert_node_labels_to_integers(G, ordering="sorted"), header=False).strip().decode())


if __name__ == "__main__":
    main()
