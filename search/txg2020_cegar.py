"""(3,B2)-CNF extremal cubic family search for TXG-2020 (mu*(G) <= k = 3n/10)."""

from __future__ import annotations

import argparse
import json
import math
import random
from pathlib import Path

import networkx as nx
from pysat.solvers import Glucose4

from txg2020_search import count_indep_dom_sets_of_size, independent_domination_number


def random_3b2_clauses(k: int, rng: random.Random) -> list[list[int]]:
    """
    Generate a random (3,B2)-CNF with k variables (1..k) and 4k/3 clauses of size 3.
    Each variable appears 2 times positively and 2 times negatively.
    """
    assert k % 3 == 0, "k must be a multiple of 3 so 4k/3 is an integer"
    c = (4 * k) // 3
    pool = []
    for v in range(1, k + 1):
        pool.extend([v, v, -v, -v])

    for _ in range(500):
        rng.shuffle(pool)
        clauses = [pool[3 * i : 3 * (i + 1)] for i in range(c)]
        # Ensure each clause has 3 distinct variables (no repeated var or tautology)
        if all(len({abs(lit) for lit in cl}) == 3 for cl in clauses):
            return clauses
    raise RuntimeError("Failed to sample valid (3,B2)-CNF without repeated variables")


def clauses_to_cubic_graph(k: int, clauses: list[list[int]]) -> nx.Graph:
    """
    Convert a (3,B2)-CNF into its corresponding connected/disconnected cubic graph on 10k/3 vertices.
    Vertices:
      0 .. k-1       : positive literals (+1 .. +k)
      k .. 2k-1      : negative literals (-1 .. -k)
      2k .. 2k+c-1   : clause vertices U
    """
    G = nx.Graph()
    for v in range(k):
        G.add_edge(v, k + v)  # matching edge M_v
    for ci, cl in enumerate(clauses):
        u = 2 * k + ci
        for lit in cl:
            node = (lit - 1) if lit > 0 else (k + (-lit - 1))
            G.add_edge(u, node)
    return G


def count_sat_solutions(k: int, clauses: list[list[int]], cap: int = 250) -> int:
    """Count satisfying assignments of the (3,B2)-CNF up to `cap`."""
    count = 0
    with Glucose4(bootstrap_with=clauses) as solver:
        while count < cap and solver.solve():
            model = solver.get_model()
            solver.add_clause([-lit for lit in model[:k]])
            count += 1
    return count


def mutate_3b2(clauses: list[list[int]], rng: random.Random) -> list[list[int]]:
    """Swap two literals between two different clauses while keeping distinct variables per clause."""
    c = len(clauses)
    new_clauses = [cl[:] for cl in clauses]
    for _ in range(30):
        i, j = rng.sample(range(c), 2)
        pi = rng.randrange(3)
        pj = rng.randrange(3)
        li, lj = new_clauses[i][pi], new_clauses[j][pj]
        if abs(li) == abs(lj):
            continue
        vars_i = {abs(x) for idx, x in enumerate(new_clauses[i]) if idx != pi}
        vars_j = {abs(x) for idx, x in enumerate(new_clauses[j]) if idx != pj}
        if abs(lj) not in vars_i and abs(li) not in vars_j:
            new_clauses[i][pi] = lj
            new_clauses[j][pj] = li
            return new_clauses
    return new_clauses


def search_3b2(k: int, iters: int, seed: int) -> dict:
    rng = random.Random(seed)
    curr_cl = random_3b2_clauses(k, rng)
    while not nx.is_connected(clauses_to_cubic_graph(k, curr_cl)):
        curr_cl = random_3b2_clauses(k, rng)

    def evaluate(clauses: list[list[int]]) -> tuple[float, int, int, int]:
        G = clauses_to_cubic_graph(k, clauses)
        if not nx.is_connected(G):
            return 1e6, 999, 999, 0
        nsat = count_sat_solutions(k, clauses, cap=200)
        if nsat > 0:
            # Want nsat -> 0 (UNSAT)
            return 100.0 + math.log1p(nsat), nsat, -1, -1
        # UNSAT! Check full independent domination number i(G)
        iv = independent_domination_number(G)
        if iv > k:
            return -1000.0, 0, iv, 0  # COUNTEREXAMPLE! (since mu*(G) <= k)
        ni = count_indep_dom_sets_of_size(G, k, cap=100)
        return float(ni), 0, iv, ni

    curr_score, curr_nsat, curr_i, curr_ni = evaluate(curr_cl)
    best = (curr_score, curr_nsat, curr_i, curr_ni, [cl[:] for cl in curr_cl])
    unsat_found = 0

    for step in range(1, iters + 1):
        if best[0] < 0:
            break
        temp = 1.5 * ((0.01 / 1.5) ** (step / iters))
        cand_cl = mutate_3b2(curr_cl, rng)
        cand_score, cand_nsat, cand_i, cand_ni = evaluate(cand_cl)
        if cand_nsat == 0:
            unsat_found += 1
        delta = cand_score - curr_score
        if delta <= 0 or rng.random() < math.exp(-delta / max(temp, 1e-9)):
            curr_cl = cand_cl
            curr_score, curr_nsat, curr_i, curr_ni = cand_score, cand_nsat, cand_i, cand_ni
            if curr_score < best[0]:
                best = (curr_score, curr_nsat, curr_i, curr_ni, [cl[:] for cl in curr_cl])

    G_best = clauses_to_cubic_graph(k, best[4])
    return {
        "k": k,
        "n": (10 * k) // 3,
        "seed": seed,
        "unsat_hits": unsat_found,
        "best_score": round(best[0], 4),
        "best_nsat": best[1],
        "best_i": best[2],
        "best_ni": best[3],
        "clauses": best[4],
        "edges": [list(e) for e in G_best.edges()],
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--k", type=int, default=12)
    parser.add_argument("--iters", type=int, default=500)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    res = search_3b2(k=args.k, iters=args.iters, seed=args.seed)
    summary = {k: v for k, v in res.items() if k not in ("edges", "clauses")}
    print(json.dumps(summary, indent=2))
    if res["best_score"] < 0:
        out = Path("candidates") / f"txg2020_3b2_k{args.k}_seed{args.seed}.json"
        out.write_text(json.dumps(res, indent=2), encoding="utf-8")
        print(f"!!! COUNTEREXAMPLE SAVED TO {out}")


if __name__ == "__main__":
    main()
