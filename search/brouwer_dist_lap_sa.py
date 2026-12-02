"""Simulated Annealing search for the Distance-Laplacian Brouwer Conjecture (Zhou et al. 2025)."""

from __future__ import annotations

import argparse
import json
import math
import random
from pathlib import Path

import networkx as nx
import numpy as np

from vns_engine import run_sa_search


def brouwer_dist_laplacian_gap(G: nx.Graph) -> tuple[float, int]:
    """Max over 1 <= r <= n-1 of (sum_{i=1}^r partial_i^L(G) - (W(G) + C(r+2, 3)))."""
    D = nx.floyd_warshall_numpy(G)
    W = 0.5 * float(D.sum())
    DL = np.diag(D.sum(axis=1)) - D
    eigs = np.linalg.eigvalsh(DL)[::-1]
    best_gap, best_r = -1e18, 1
    pref = 0.0
    for r in range(1, len(eigs)):
        pref += float(eigs[r - 1])
        gap = pref - (W + math.comb(r + 2, 3))
        if gap > best_gap:
            best_gap, best_r = gap, r
    return best_gap, best_r


def build_seeds(n: int, rng: random.Random) -> list[nx.Graph]:
    seeds: list[nx.Graph] = []
    # Brooms
    for p in (3, max(4, n // 3), n // 2):
        q = n - p
        if q >= 2:
            B = nx.path_graph(p)
            B.add_edges_from((p - 1, p + i) for i in range(q))
            seeds.append(B)
    # Lollipops
    for p in (max(3, n // 3), n // 2):
        q = n - p
        if q >= 2:
            seeds.append(nx.lollipop_graph(p, q))
    # Barbell / 2-cliques + bridge
    a = n // 2
    b = n - a
    if a >= 3 and b >= 3:
        G = nx.disjoint_union(nx.complete_graph(a), nx.complete_graph(b))
        G.add_edge(a - 1, a)
        seeds.append(G)
    # Random connected
    for _ in range(5):
        G = nx.erdos_renyi_graph(n, 0.25, seed=rng.randint(0, 10**9))
        if nx.is_connected(G):
            seeds.append(G)
    return seeds


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--ns", type=int, nargs="+", default=[12, 18, 24, 30])
    parser.add_argument("--iters", type=int, default=2000)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    rng = random.Random(args.seed)
    for n in args.ns:
        seeds = build_seeds(n, rng)
        res = run_sa_search(
            seeds,
            lambda G: brouwer_dist_laplacian_gap(G)[0],
            seed=args.seed + n,
            max_iters=args.iters,
            keep_connected=True,
            t_start=2.0,
            t_end=0.01,
        )
        gap, best_r = brouwer_dist_laplacian_gap(res.best_graph)
        print(f"n={n:2d}: best_gap={gap:+.4f} at r={best_r} (counterexample={res.counterexample_found})")
        if res.counterexample_found:
            out = Path("candidates") / f"brouwer_dl_n{n}_r{best_r}.json"
            out.write_text(json.dumps({
                "n": n, "r": best_r, "gap": gap,
                "edges": [list(e) for e in res.best_graph.edges()]
            }, indent=2), encoding="utf-8")
            print(f"!!! COUNTEREXAMPLE SAVED TO {out}")


if __name__ == "__main__":
    main()
