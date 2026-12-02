"""Simulated Annealing search over connected 4-regular graphs for TXG-2020 (i(G) <= mu*(G))."""

from __future__ import annotations

import argparse
import json
import math
import random
from pathlib import Path

import networkx as nx

from txg2020_search import (
    count_indep_dom_sets_of_size,
    independent_domination_number,
    min_maximal_matching_number,
)


def sa_4regular(n: int, iters: int, seed: int) -> dict:
    rng = random.Random(seed)
    while True:
        G = nx.random_regular_graph(4, n, seed=rng.randint(0, 10**9))
        if nx.is_connected(G):
            break

    def score(H: nx.Graph) -> tuple[float, int, int]:
        iv = independent_domination_number(H)
        mv = min_maximal_matching_number(H)
        margin = mv - iv
        ni = count_indep_dom_sets_of_size(H, iv, cap=50)
        return margin + 0.01 * math.log1p(ni), iv, mv

    curr_g = G
    curr_s, curr_i, curr_m = score(curr_g)
    best_g, best_s, best_i, best_m = curr_g.copy(), curr_s, curr_i, curr_m

    for step in range(1, iters + 1):
        if best_m - best_i < 0:
            break
        temp = 0.25 * ((0.002 / 0.25) ** (step / iters))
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
        "r": 4,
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
    parser.add_argument("--n", type=int, default=28)
    parser.add_argument("--iters", type=int, default=300)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    res = sa_4regular(n=args.n, iters=args.iters, seed=args.seed)
    print(json.dumps({k: v for k, v in res.items() if k != "edges"}, indent=2))
    if res["best_margin"] < 0:
        out = Path("candidates") / f"txg2020_r4_n{args.n}_seed{args.seed}.json"
        out.write_text(json.dumps(res, indent=2), encoding="utf-8")
        print(f"!!! COUNTEREXAMPLE SAVED TO {out}")


if __name__ == "__main__":
    main()
