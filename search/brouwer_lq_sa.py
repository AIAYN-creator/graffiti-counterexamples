"""SA search for Brouwer L(G) (k>=4), Q(G) (k>=3 non-bipartite), and D^L/D^Q at D=3."""

from __future__ import annotations

import argparse
import json
import math
import random
from pathlib import Path

import networkx as nx
import numpy as np

from brouwer_suite import dl_gap, dq_gap, is_path, q_brouwer_gap


def l_brouwer_gap(G: nx.Graph, k_min: int = 4) -> tuple[float, int]:
    A = nx.to_numpy_array(G, dtype=float)
    L = np.diag(A.sum(axis=1)) - A
    lam = np.linalg.eigvalsh(L)[::-1]
    m = G.number_of_edges()
    best_gap, best_k = -1e18, k_min
    pref = float(np.sum(lam[: k_min - 1]))
    for k in range(k_min, len(lam) + 1):
        pref += float(lam[k - 1])
        gap = pref - (m + math.comb(k + 1, 2))
        if gap > best_gap:
            best_gap, best_k = gap, k
    return best_gap, best_k


def gen_lq_seeds(n_min: int = 15, n_max: int = 30) -> list[tuple[str, nx.Graph]]:
    seeds: list[tuple[str, nx.Graph]] = []
    for n in range(n_min, n_max + 1, 3):
        # Threshold multi-tier (gap = 0 on L(G))
        for a in (4, 6):
            for b in (2, 3):
                c = n - a - b
                if c >= 2 and a < n:
                    G = nx.complete_graph(a)
                    G.add_edges_from(nx.complete_graph(range(a, a + b)).edges())
                    G.add_nodes_from(range(a + b, n))
                    G.add_edges_from((u, v) for u in range(a) for v in range(a, n))
                    seeds.append((f"threshold_{a}_{b}_{c}", G))
        # Independent hubs K_k^c join H (non-bipartite) for Q(G)
        for k in (3, 4, 5):
            rem = n - k
            if rem >= 6:
                H_tri = nx.Graph()
                H_tri.add_nodes_from(range(k, n))
                for i in range(k, n - 2, 3):
                    H_tri.add_edges_from([(i, i + 1), (i + 1, i + 2), (i, i + 2)])
                H_tri.add_edges_from((u, v) for u in range(k) for v in range(k, n))
                seeds.append((f"indep_hubs_{k}_tri_{rem}", H_tri))
                c_len = rem if rem % 2 == 1 else rem - 1
                H_cyc = nx.cycle_graph(range(k, k + c_len))
                if c_len < rem:
                    H_cyc.add_edge(k, n - 1)
                H_cyc.add_edges_from((u, v) for u in range(k) for v in range(k, n))
                seeds.append((f"indep_hubs_{k}_cyc_{rem}", H_cyc))
    return seeds


def sa_2switch_and_flip(
    seeds: list[nx.Graph],
    fitness_fn,
    *,
    iters: int = 1200,
    seed: int = 42,
    t0: float = 0.05,
    t1: float = 0.002,
) -> tuple[nx.Graph, float]:
    rng = random.Random(seed)
    best_g = max(seeds, key=fitness_fn).copy()
    best_f = fitness_fn(best_g)
    curr_g = best_g.copy()
    curr_f = best_f
    for step in range(1, iters + 1):
        if best_f > 1e-7:
            break
        temp = t0 * ((t1 / t0) ** (step / iters))
        cand = curr_g.copy()
        if rng.random() < 0.7:
            try:
                nx.connected_double_edge_swap(cand, nswap=1, seed=rng.randint(0, 10**9))
            except nx.NetworkXError:
                continue
        else:
            u, v = rng.sample(list(cand.nodes()), 2)
            if cand.has_edge(u, v):
                cand.remove_edge(u, v)
                if not nx.is_connected(cand):
                    continue
            else:
                cand.add_edge(u, v)
        cf = fitness_fn(cand)
        if cf >= curr_f or rng.random() < math.exp((cf - curr_f) / max(temp, 1e-9)):
            curr_g, curr_f = cand, cf
            if curr_f > best_f:
                best_g, best_f = curr_g.copy(), curr_f
    return best_g, best_f


def main() -> None:
    seeds_named = gen_lq_seeds(15, 30)
    seeds = [g for _, g in seeds_named]
    best_q_g, best_q_f = sa_2switch_and_flip(
        seeds,
        lambda G: -1e6 if nx.is_bipartite(G) else q_brouwer_gap(G, k_min=3)[0],
        iters=1500,
        seed=42,
    )
    qg, qk = q_brouwer_gap(best_q_g, k_min=3)
    print(f"Q(G) k>=3 non-bipartite best_gap={qg:+.6f} at k={qk} (n={best_q_g.number_of_nodes()}, m={best_q_g.number_of_edges()})")

    best_l_g, best_l_f = sa_2switch_and_flip(
        seeds,
        lambda G: l_brouwer_gap(G, k_min=4)[0],
        iters=1500,
        seed=43,
    )
    lg, lk = l_brouwer_gap(best_l_g, k_min=4)
    print(f"L(G) k>=4 best_gap={lg:+.6f} at k={lk} (n={best_l_g.number_of_nodes()}, m={best_l_g.number_of_edges()})")

    # Also test D^L with D=3 and delta >= 2 (n=8..20)
    rng = random.Random(7)
    for n in (8, 12, 16, 20):
        d3_seeds = []
        for _ in range(25):
            G = nx.erdos_renyi_graph(n, 0.35, seed=rng.randint(0, 10**9))
            if nx.is_connected(G) and nx.diameter(G) <= 3 and min(d for _, d in G.degree()) >= 2:
                d3_seeds.append(G)
        if not d3_seeds:
            continue
        bg, bf = sa_2switch_and_flip(
            d3_seeds,
            lambda G: -1e6 if (nx.diameter(G) > 3 or min(d for _, d in G.degree()) < 2) else dl_gap(G)[0],
            iters=1000,
            seed=10 + n,
            t0=0.5,
            t1=0.01,
        )
        g, r = dl_gap(bg)
        print(f"D^L (D<=3, delta>=2) n={n:2d}: best_gap={g:+.4f} at r={r}")


if __name__ == "__main__":
    main()
