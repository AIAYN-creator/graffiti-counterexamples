"""Test 3 open 2026 distance-spectral conjectures:
A: arXiv:2608.10629 (min partial_2 of normalized distance Laplacian D^L_norm)
B: arXiv:2302.11459 (max partial_n of normalized distance Laplacian D^L_norm)
C: arXiv:2610.34114 (min rho(D(T)) among trees with max degree Delta=3, n=11..15)
"""

from __future__ import annotations

import math
import random
from pathlib import Path

import networkx as nx
import numpy as np

from brouwer_dq_d3_mckay import decode_g6_batch, download_mckay
from vns_engine import run_sa_search


def norm_dist_lap_eigs(G: nx.Graph) -> np.ndarray:
    D = nx.floyd_warshall_numpy(G)
    Tr = D.sum(axis=1)
    inv_sqrt = 1.0 / np.sqrt(Tr)
    M = np.eye(len(Tr)) - (inv_sqrt[:, None] * D * inv_sqrt[None, :])
    return np.linalg.eigvalsh(M)


def dist_spectral_radius(G: nx.Graph) -> float:
    D = nx.floyd_warshall_numpy(G)
    return float(np.linalg.eigvalsh(D)[-1])


def levelwise_complete_3ary_tree(n: int) -> nx.Graph:
    """Root has deg 3, internal nodes have 2 children (total deg 3), filled level by level."""
    T = nx.Graph()
    T.add_node(0)
    nxt = 1
    q = [0]
    while nxt < n and q:
        u = q.pop(0)
        cap = 3 if u == 0 else 2
        for _ in range(cap):
            if nxt >= n:
                break
            T.add_edge(u, nxt)
            q.append(nxt)
            nxt += 1
    return T


def test_conjecture_c() -> None:
    print("=== Conjecture C (arXiv:2610.34114): min rho(D(T)) for Delta=3 trees, n=11..15 ===")
    for n in range(11, 16):
        T_star = levelwise_complete_3ary_tree(n)
        rho_star = dist_spectral_radius(T_star)
        best_rho = rho_star
        best_edges = None
        count = 0
        for T in nx.nonisomorphic_trees(n):
            if max(d for _, d in T.degree()) != 3:
                continue
            count += 1
            rho = dist_spectral_radius(T)
            if rho < best_rho - 1e-9:
                best_rho = rho
                best_edges = list(T.edges())
        print(f"  n={n:2d}: checked {count:4d} trees | rho(T*)={rho_star:.6f} | best={best_rho:.6f} | HIT={best_edges is not None}")
        if best_edges is not None:
            print(f"    !!! COUNTEREXAMPLE edges: {best_edges}")


def test_conjectures_a_b_on_n8() -> None:
    print("\n=== Conjectures A & B on all 11,117 connected graphs of n=8 ===")
    path = download_mckay(8)
    lines = [l.strip() for l in path.read_bytes().splitlines() if l.strip()]
    A_all = decode_g6_batch(lines, 8)
    # Reference bounds at n=8:
    k44 = nx.complete_bipartite_graph(4, 4)
    target_p2 = float(norm_dist_lap_eigs(k44)[1])
    best_pn = -1.0
    best_pn_g6 = ""
    for n1 in range(2, 7):
        for n3 in range(2, 8 - n1 + 1):
            n2 = 8 + 2 - n1 - n3
            if n2 < 2:
                continue
            # KPK(n1, n2, n3)
            G = nx.complete_graph(n1)
            off = n1
            G.add_edges_from(nx.complete_graph(range(off, off + n3)).edges())
            prev = n1 - 1
            for step in range(n2 - 2):
                v = n1 + n3 + step
                G.add_edge(prev, v)
                prev = v
            G.add_edge(prev, off)
            pn = float(norm_dist_lap_eigs(G)[-1])
            if pn > best_pn:
                best_pn = pn
                best_pn_g6 = f"KPK({n1},{n2},{n3})"

    min_p2 = 1e9
    min_p2_g6 = ""
    max_pn = -1.0
    max_pn_g6 = ""

    for idx, line in enumerate(lines):
        G = nx.from_numpy_array(A_all[idx])
        eigs = norm_dist_lap_eigs(G)
        p2, pn = float(eigs[1]), float(eigs[-1])
        if p2 < min_p2:
            min_p2 = p2
            min_p2_g6 = line.decode()
        if pn > max_pn:
            max_pn = pn
            max_pn_g6 = line.decode()

    print(f"  Conj A (min partial_2): K_{{4,4}}={target_p2:.6f} | exhaustive min={min_p2:.6f} ({min_p2_g6})")
    print(f"  Conj B (max partial_n): best KPK={best_pn:.6f} ({best_pn_g6}) | exhaustive max={max_pn:.6f} ({max_pn_g6})")


if __name__ == "__main__":
    test_conjecture_c()
    test_conjectures_a_b_on_n8()
