"""Exact SAT solvers and counterexample search for TXG-2020: i(G) <= mu*(G) for r-regular graphs."""

from __future__ import annotations

import argparse
import json
import math
import random
from pathlib import Path

import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Glucose4


def independent_domination_number(G: nx.Graph) -> int:
    """Exact independent domination number i(G) via SAT + binary search."""
    nodes = list(G.nodes())
    n = len(nodes)
    if n == 0:
        return 0
    idx = {u: i + 1 for i, u in enumerate(nodes)}

    clauses: list[list[int]] = []
    for u, v in G.edges():
        clauses.append([-idx[u], -idx[v]])
    for u in nodes:
        clauses.append([idx[u]] + [idx[v] for v in G.neighbors(u)])

    lo, hi = 1, n
    best = n
    while lo <= hi:
        mid = (lo + hi) // 2
        with Glucose4(bootstrap_with=clauses) as solver:
            cnf = CardEnc.atmost(lits=list(range(1, n + 1)), bound=mid, top_id=n)
            for cl in cnf.clauses:
                solver.add_clause(cl)
            if solver.solve():
                best = mid
                hi = mid - 1
            else:
                lo = mid + 1
    return best


def count_indep_dom_sets_of_size(G: nx.Graph, k: int, cap: int = 200) -> int:
    """Count independent dominating sets of size <= k, capped at `cap`."""
    nodes = list(G.nodes())
    n = len(nodes)
    idx = {u: i + 1 for i, u in enumerate(nodes)}

    clauses: list[list[int]] = []
    for u, v in G.edges():
        clauses.append([-idx[u], -idx[v]])
    for u in nodes:
        clauses.append([idx[u]] + [idx[v] for v in G.neighbors(u)])

    cnf = CardEnc.atmost(lits=list(range(1, n + 1)), bound=k, top_id=n)
    clauses.extend(cnf.clauses)

    count = 0
    with Glucose4(bootstrap_with=clauses) as solver:
        while count < cap and solver.solve():
            model = solver.get_model()
            chosen = [lit for lit in model[:n] if lit > 0]
            # Block this exact subset (or superset/subset)
            solver.add_clause([-lit for lit in model[:n] if lit > 0] + [-lit for lit in model[:n] if lit < 0])
            count += 1
    return count


def min_maximal_matching_number(G: nx.Graph) -> int:
    """Exact minimum maximal matching size mu*(G) = i(L(G)) via SAT + binary search."""
    edges = list(G.edges())
    m = len(edges)
    if m == 0:
        return 0
    e_idx = {e: i + 1 for i, e in enumerate(edges)}

    inc: dict[object, list[int]] = {u: [] for u in G.nodes()}
    for e in edges:
        u, v = e
        ei = e_idx[e]
        inc[u].append(ei)
        inc[v].append(ei)

    clauses: list[list[int]] = []
    top_id = m
    # Matching constraint: at most 1 incident edge per vertex
    for u, elist in inc.items():
        if len(elist) > 1:
            cnf = CardEnc.atmost(lits=elist, bound=1, top_id=top_id)
            top_id = max(top_id, cnf.nv)
            clauses.extend(cnf.clauses)

    # Maximality constraint: every edge e must touch at least one chosen edge
    for u, v in edges:
        touching = list(dict.fromkeys(inc[u] + inc[v]))
        clauses.append(touching)

    lo, hi = 1, m
    best = m
    while lo <= hi:
        mid = (lo + hi) // 2
        with Glucose4(bootstrap_with=clauses) as solver:
            cnf = CardEnc.atmost(lits=list(range(1, m + 1)), bound=mid, top_id=top_id)
            for cl in cnf.clauses:
                solver.add_clause(cl)
            if solver.solve():
                best = mid
                hi = mid - 1
            else:
                lo = mid + 1
    return best


def generalized_petersen(n: int, k: int) -> nx.Graph:
    """Construct Generalized Petersen graph GP(n, k)."""
    G = nx.Graph()
    for i in range(n):
        G.add_edge(f"u{i}", f"u{(i + 1) % n}")
        G.add_edge(f"u{i}", f"v{i}")
        G.add_edge(f"v{i}", f"v{(i + k) % n}")
    return nx.convert_node_labels_to_integers(G)


def flower_snark(k: int) -> nx.Graph:
    """Construct Flower Snark J_k for odd k >= 3."""
    G = nx.Graph()
    for i in range(k):
        G.add_edge(("a", i), ("b", i))
        G.add_edge(("a", i), ("c", i))
        G.add_edge(("a", i), ("d", i))
    for i in range(k):
        nxt = (i + 1) % k
        G.add_edge(("b", i), ("b", nxt))
        if i < k - 1:
            G.add_edge(("c", i), ("c", nxt))
            G.add_edge(("d", i), ("d", nxt))
        else:
            G.add_edge(("c", i), ("d", 0))
            G.add_edge(("d", i), ("c", 0))
    return nx.convert_node_labels_to_integers(G)


def mobius_ladder(n_half: int) -> nx.Graph:
    """Construct Mobius ladder M_{2*n_half}."""
    return nx.circulant_graph(2 * n_half, [1, n_half])


def check_graph(G: nx.Graph, label: str) -> tuple[int, int, int]:
    """Return (margin = mu* - i, i, mu*)."""
    i_val = independent_domination_number(G)
    mu_star = min_maximal_matching_number(G)
    margin = mu_star - i_val
    if margin < 0:
        print(f"!!! COUNTEREXAMPLE FOUND [{label}]: n={G.number_of_nodes()}, i={i_val}, mu*={mu_star}")
    return margin, i_val, mu_star


def run_parametric_sweep(max_gp_n: int = 35) -> list[dict]:
    tight = []
    # Generalized Petersen GP(n, k)
    for n in range(5, max_gp_n + 1):
        for k in range(1, n // 2):
            if math.gcd(n, k) > 1 and n % 2 == 0 and k == n // 2:
                continue
            G = generalized_petersen(n, k)
            if not nx.is_connected(G):
                continue
            degs = {d for _, d in G.degree()}
            if degs != {3}:
                continue
            margin, iv, mv = check_graph(G, f"GP({n},{k})")
            if margin <= 0:
                tight.append({"name": f"GP({n},{k})", "n": G.number_of_nodes(), "i": iv, "mu_star": mv, "margin": margin})

    # Flower snarks J_k
    for k in range(3, 19, 2):
        G = flower_snark(k)
        margin, iv, mv = check_graph(G, f"J_{k}")
        if margin <= 0:
            tight.append({"name": f"J_{k}", "n": G.number_of_nodes(), "i": iv, "mu_star": mv, "margin": margin})

    # Mobius ladders
    for n_half in range(3, 25):
        G = mobius_ladder(n_half)
        margin, iv, mv = check_graph(G, f"M_{2*n_half}")
        if margin <= 0:
            tight.append({"name": f"M_{2*n_half}", "n": G.number_of_nodes(), "i": iv, "mu_star": mv, "margin": margin})

    return tight


def sa_cubic_search(n: int, iters: int, seed: int) -> dict:
    """Simulated annealing over connected cubic graphs on n vertices minimizing (mu* - i)."""
    rng = random.Random(seed)
    while True:
        G = nx.random_regular_graph(3, n, seed=rng.randint(0, 10**9))
        if nx.is_connected(G):
            break

    def score(H: nx.Graph) -> tuple[float, int, int]:
        iv = independent_domination_number(H)
        mv = min_maximal_matching_number(H)
        margin = mv - iv
        # Minimize margin; break ties by minimizing number of min independent dominating sets
        ni = count_indep_dom_sets_of_size(H, iv, cap=60)
        return margin + 0.01 * math.log1p(ni), iv, mv

    curr_g = G
    curr_s, curr_i, curr_m = score(curr_g)
    best_g, best_s, best_i, best_m = curr_g.copy(), curr_s, curr_i, curr_m

    for step in range(1, iters + 1):
        if best_m - best_i < 0:
            break
        temp = 0.2 * ((0.002 / 0.2) ** (step / iters))
        cand_g = curr_g.copy()
        try:
            nx.connected_double_edge_swap(cand_g, nswap=1, seed=rng.randint(0, 10**9))
        except nx.NetworkXError:
            continue
        cand_s, cand_i, cand_m = score(cand_g)
        delta = cand_s - curr_s
        if delta <= 0 or rng.random() < math.exp(-delta / max(temp, 1e-9)):
            curr_g, curr_s, curr_i, curr_m = cand_g, cand_s, cand_i, cand_m
            if curr_s < best_s:
                best_g, best_s, best_i, best_m = curr_g.copy(), curr_s, curr_i, curr_m

    return {
        "n": n,
        "seed": seed,
        "best_margin": best_m - best_i,
        "best_score": round(best_s, 4),
        "i": best_i,
        "mu_star": best_m,
        "edges": [list(e) for e in best_g.edges()],
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["sweep", "sa"], default="sweep")
    parser.add_argument("--max-gp-n", type=int, default=26)
    parser.add_argument("--n", type=int, default=24)
    parser.add_argument("--iters", type=int, default=400)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    if args.mode == "sweep":
        tight = run_parametric_sweep(max_gp_n=args.max_gp_n)
        print(f"Parametric sweep complete. Tight/counterexample cases ({len(tight)}):")
        for item in tight:
            print(" ", item)
    else:
        res = sa_cubic_search(n=args.n, iters=args.iters, seed=args.seed)
        print(json.dumps({k: v for k, v in res.items() if k != "edges"}, indent=2))
        if res["best_margin"] < 0:
            out = Path("candidates") / f"txg2020_n{args.n}_seed{args.seed}.json"
            out.write_text(json.dumps(res, indent=2), encoding="utf-8")
            print(f"Saved counterexample to {out}")


if __name__ == "__main__":
    main()
