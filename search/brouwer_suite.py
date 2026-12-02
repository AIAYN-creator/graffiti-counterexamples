"""Suite testing Distance-Laplacian D^L (bounded D / small r), Signless D^Q (non-paths), and Q(G) Brouwer conjectures."""

from __future__ import annotations

import json
import math
import random
from pathlib import Path

import networkx as nx
import numpy as np

from vns_engine import run_sa_search


def dl_gap(G: nx.Graph, max_r: int | None = None) -> tuple[float, int]:
    D = nx.floyd_warshall_numpy(G)
    W = 0.5 * float(D.sum())
    DL = np.diag(D.sum(axis=1)) - D
    eigs = np.linalg.eigvalsh(DL)[::-1]
    limit = len(eigs) - 1 if max_r is None else min(max_r, len(eigs) - 1)
    best_gap, best_r, pref = -1e18, 1, 0.0
    for r in range(1, limit + 1):
        pref += float(eigs[r - 1])
        gap = pref - (W + math.comb(r + 2, 3))
        if gap > best_gap:
            best_gap, best_r = gap, r
    return best_gap, best_r


def dq_gap(G: nx.Graph) -> tuple[float, int]:
    D = nx.floyd_warshall_numpy(G)
    W = 0.5 * float(D.sum())
    DQ = np.diag(D.sum(axis=1)) + D
    eigs = np.linalg.eigvalsh(DQ)[::-1]
    best_gap, best_k, pref = -1e18, 1, 0.0
    for k in range(1, len(eigs) + 1):
        pref += float(eigs[k - 1])
        gap = pref - (W + math.comb(k + 2, 3))
        if gap > best_gap:
            best_gap, best_k = gap, k
    return best_gap, best_k


def q_brouwer_gap(G: nx.Graph, k_min: int = 3) -> tuple[float, int]:
    A = nx.to_numpy_array(G, dtype=float)
    Q = np.diag(A.sum(axis=1)) + A
    q = np.linalg.eigvalsh(Q)[::-1]
    m = G.number_of_edges()
    best_gap, best_k = -1e18, k_min
    pref = float(np.sum(q[: k_min - 1]))
    for k in range(k_min, len(q) + 1):
        pref += float(q[k - 1])
        gap = pref - (m + math.comb(k + 1, 2))
        if gap > best_gap:
            best_gap, best_k = gap, k
    return best_gap, best_k


def is_path(G: nx.Graph) -> bool:
    degs = sorted(d for _, d in G.degree())
    n = len(degs)
    return n >= 2 and degs[0] == 1 and degs[1] == 1 and all(d == 2 for d in degs[2:])


def main() -> None:
    print("=== 1. Signless Distance-Laplacian D^Q on non-path elongated graphs ===")
    dq_hits = []
    for n in range(4, 21):
        cands = [
            (f"C_{n}", nx.cycle_graph(n)),
            (f"broom_{n-2}_2", nx.Graph(list(nx.path_graph(n - 2).edges()) + [(n - 3, n - 2), (n - 3, n - 1)])),
        ]
        if n >= 5:
            cands.append((f"tadpole_3_{n-3}", nx.tadpole_graph(3, n - 3)))
        for name, G in cands:
            if is_path(G):
                continue
            gap, k = dq_gap(G)
            if gap > 1e-7:
                dq_hits.append((name, n, k, round(gap, 4)))
    print(f"D^Q non-path violations found: {len(dq_hits)}")
    for h in dq_hits[:10]:
        print(" ", h)
    if dq_hits:
        Path("candidates/brouwer_dq_nonpath_hits.json").write_text(
            json.dumps([{"name": h[0], "n": h[1], "k": h[2], "gap": h[3]} for h in dq_hits], indent=2),
            encoding="utf-8",
        )

    print("\n=== 2. D^L(G) SA restricted to D=3 (n<=28) and D=4 (n<=36) ===")
    rng = random.Random(42)
    for target_d, ns in ((3, [8, 12, 18, 24]), (4, [10, 16, 22, 28])):
        for n in ns:
            seeds = []
            for _ in range(15):
                G = nx.erdos_renyi_graph(n, 0.3, seed=rng.randint(0, 10**9))
                if nx.is_connected(G) and nx.diameter(G) <= target_d:
                    seeds.append(G)
            if not seeds:
                continue
            def fit_dl(G: nx.Graph, td: int = target_d) -> float:
                if nx.diameter(G) > td or is_path(G):
                    return -1e6
                return dl_gap(G, max_r=None)[0]
            res = run_sa_search(seeds, fit_dl, seed=42 + n, max_iters=600, keep_connected=True)
            g_all, r_all = dl_gap(res.best_graph)
            g_r3, r_r3 = dl_gap(res.best_graph, max_r=3)
            print(f"  D<={target_d} n={n:2d}: best_gap={g_all:+.4f} (r={r_all}), best_gap_r<=3={g_r3:+.4f} (r={r_r3})")

    print("\n=== 3. Signless Laplacian Q(G) (k>=3, non-bipartite) SA ===")
    for n in (15, 22, 30):
        seeds = [nx.complete_graph(n)]
        for _ in range(5):
            G = nx.erdos_renyi_graph(n, 0.4, seed=rng.randint(0, 10**9))
            if nx.is_connected(G) and not nx.is_bipartite(G):
                seeds.append(G)
        def fit_q(G: nx.Graph) -> float:
            if nx.is_bipartite(G):
                return -1e6
            return q_brouwer_gap(G, k_min=3)[0]
        res = run_sa_search(seeds, fit_q, seed=100 + n, max_iters=800, keep_connected=True)
        gap, bk = q_brouwer_gap(res.best_graph, k_min=3)
        print(f"  Q(G) n={n:2d}: best_gap={gap:+.4f} at k={bk}")


if __name__ == "__main__":
    main()
