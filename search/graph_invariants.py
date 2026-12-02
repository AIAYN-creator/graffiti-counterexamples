"""Exact and fast graph invariants for TxGraffiti / AutoGraphiX counterexample search."""

from __future__ import annotations

import itertools
import math
from typing import Iterable

import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Glucose4


def independence_number(G: nx.Graph) -> int:
    """Exact independence number alpha(G) via maximum clique on the complement."""
    if G.number_of_nodes() == 0:
        return 0
    comp = nx.complement(G)
    return max((len(c) for c in nx.find_cliques(comp)), default=0)


def domination_number(G: nx.Graph) -> int:
    """Exact domination number gamma(G) using a SAT solver with binary search."""
    nodes = list(G.nodes())
    n = len(nodes)
    if n == 0:
        return 0
    idx = {u: i + 1 for i, u in enumerate(nodes)}

    base_clauses = []
    for u in nodes:
        closed_nb = [idx[u]] + [idx[v] for v in G.neighbors(u)]
        base_clauses.append(closed_nb)

    lo, hi = 1, n
    best = n
    while lo <= hi:
        mid = (lo + hi) // 2
        with Glucose4(bootstrap_with=base_clauses) as solver:
            cnf = CardEnc.atmost(lits=list(range(1, n + 1)), bound=mid, top_id=n)
            for cl in cnf.clauses:
                solver.add_clause(cl)
            if solver.solve():
                best = mid
                hi = mid - 1
            else:
                lo = mid + 1
    return best


def _zero_forcing_closure(adj: list[list[int]], initial_mask: int, n: int) -> int:
    """Propagate zero forcing color-change rule from initial bitmask."""
    filled = initial_mask
    changed = True
    while changed:
        changed = False
        for u in range(n):
            if not (filled & (1 << u)):
                continue
            unfilled_nb = -1
            count = 0
            for v in adj[u]:
                if not (filled & (1 << v)):
                    unfilled_nb = v
                    count += 1
                    if count > 1:
                        break
            if count == 1:
                filled |= 1 << unfilled_nb
                changed = True
    return filled


def zero_forcing_number(G: nx.Graph) -> int:
    """Exact zero forcing number Z(G) by iterative deepening on set size."""
    nodes = list(G.nodes())
    n = len(nodes)
    if n == 0:
        return 0
    idx = {u: i for i, u in enumerate(nodes)}
    adj = [[idx[v] for v in G.neighbors(u)] for u in nodes]
    full_mask = (1 << n) - 1

    for k in range(1, n + 1):
        for comb in itertools.combinations(range(n), k):
            mask = 0
            for u in comb:
                mask |= 1 << u
            if _zero_forcing_closure(adj, mask, n) == full_mask:
                return k
    return n


def matching_number(G: nx.Graph) -> int:
    """Exact maximum matching size mu(G)."""
    return len(nx.max_weight_matching(G, maxcardinality=True))


def proximity_and_remoteness(G: nx.Graph) -> tuple[float, float]:
    """Return (proximity pi(G), remoteness rho(G)) for a connected graph."""
    n = G.number_of_nodes()
    if n <= 1:
        return (0.0, 0.0)
    dist = nx.floyd_warshall_numpy(G)
    if np.isinf(dist).any():
        raise ValueError("Graph must be connected to compute proximity and remoteness.")
    avg_dists = dist.sum(axis=1) / (n - 1)
    return float(avg_dists.min()), float(avg_dists.max())


def eccentricity_stats(G: nx.Graph) -> tuple[int, int, float]:
    """Return (radius, diameter, average_eccentricity) for a connected graph."""
    ecc = nx.eccentricity(G)
    vals = list(ecc.values())
    return min(vals), max(vals), float(sum(vals) / len(vals))


def randic_index(G: nx.Graph) -> float:
    """Randic connectivity index R(G) = sum_{(u,v) in E} (deg(u) * deg(v))^(-1/2)."""
    total = 0.0
    for u, v in G.edges():
        du = G.degree(u)
        dv = G.degree(v)
        if du > 0 and dv > 0:
            total += 1.0 / math.sqrt(du * dv)
    return total


def spectral_invariants(G: nx.Graph) -> dict[str, float]:
    """Adjacency spectral radius, graph energy, and algebraic connectivity."""
    n = G.number_of_nodes()
    if n == 0:
        return {"spectral_radius": 0.0, "energy": 0.0, "algebraic_connectivity": 0.0}
    A = nx.to_numpy_array(G, dtype=float)
    evals = np.linalg.eigvalsh(A)
    L = np.diag(A.sum(axis=1)) - A
    levals = np.linalg.eigvalsh(L)
    return {
        "spectral_radius": float(evals[-1]),
        "energy": float(np.abs(evals).sum()),
        "algebraic_connectivity": float(levals[1]) if n >= 2 else 0.0,
    }


def annihilation_number(G: nx.Graph) -> int:
    """Annihilation number a(G): max k such that sum of k smallest degrees <= |E|."""
    degs = sorted(d for _, d in G.degree())
    m = G.number_of_edges()
    acc = 0
    k = 0
    for d in degs:
        if acc + d <= m:
            acc += d
            k += 1
        else:
            break
    return k


def havel_hakimi_residue(G: nx.Graph) -> int:
    """Havel-Hakimi residue R(G): number of zeros left after iterative reductions."""
    seq = sorted((d for _, d in G.degree()), reverse=True)
    while seq and seq[0] > 0:
        d = seq.pop(0)
        if d > len(seq):
            return 0
        for i in range(d):
            seq[i] -= 1
        seq.sort(reverse=True)
    return len(seq)
