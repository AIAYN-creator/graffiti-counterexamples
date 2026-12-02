"""Simulated Annealing / VNS counterexample search for TXG-2023: mu*(G) <= H(G)."""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path

import networkx as nx

from txg2020_search import min_maximal_matching_number
from vns_engine import run_sa_search


def harmonic_index(G: nx.Graph) -> float:
    """H(G) = sum_{uv in E} 2 / (deg(u) + deg(v))."""
    total = 0.0
    for u, v in G.edges():
        du = G.degree(u)
        dv = G.degree(v)
        if du + dv > 0:
            total += 2.0 / (du + dv)
    return total


def build_seed_graphs(n: int, rng: random.Random) -> list[nx.Graph]:
    seeds: list[nx.Graph] = []
    # 1. Perturbed complete bipartite graphs K_{a,b}
    a = n // 2
    b = n - a
    if a >= 2 and b >= 2:
        K = nx.complete_bipartite_graph(a, b)
        seeds.append(K)
        # Add edges inside one side
        K2 = K.copy()
        for u in range(a - 1):
            K2.add_edge(u, u + 1)
        seeds.append(K2)

    # 2. Dense core + pendant/star attachments
    core_sz = max(3, n // 2)
    C = nx.complete_graph(core_sz)
    for v in range(core_sz, n):
        C.add_edge(v, rng.randrange(core_sz))
    seeds.append(C)

    # 3. Random connected Erdős-Rényi graphs
    for p in (0.25, 0.45):
        for _ in range(20):
            G = nx.erdos_renyi_graph(n, p, seed=rng.randint(0, 10**9))
            if nx.is_connected(G):
                seeds.append(G)
                break
    return seeds


def fitness_txg2023(G: nx.Graph) -> float:
    """Maximize mu*(G) - H(G). > 0 means counterexample!"""
    mu_star = min_maximal_matching_number(G)
    h_val = harmonic_index(G)
    return mu_star - h_val


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, default=14)
    parser.add_argument("--iters", type=int, default=1200)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    rng = random.Random(args.seed)
    seeds = build_seed_graphs(args.n, rng)
    res = run_sa_search(
        seeds,
        fitness_txg2023,
        seed=args.seed,
        max_iters=args.iters,
        keep_connected=True,
        degree_preserving=False,
        t_start=0.5,
        t_end=0.005,
    )
    mu_star = min_maximal_matching_number(res.best_graph)
    h_val = harmonic_index(res.best_graph)
    summary = {
        "n": args.n,
        "m": res.best_graph.number_of_edges(),
        "seed": args.seed,
        "iterations": res.iterations,
        "mu_star": mu_star,
        "H": round(h_val, 6),
        "margin_mu_minus_H": round(mu_star - h_val, 6),
        "counterexample_found": res.counterexample_found,
    }
    print(json.dumps(summary, indent=2))
    if res.counterexample_found:
        out = Path("candidates") / f"txg2023_n{args.n}_seed{args.seed}.json"
        summary["edges"] = [list(e) for e in res.best_graph.edges()]
        out.write_text(json.dumps(summary, indent=2), encoding="utf-8")
        print(f"!!! COUNTEREXAMPLE SAVED TO {out}")


if __name__ == "__main__":
    main()
