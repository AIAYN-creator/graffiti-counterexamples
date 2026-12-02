"""Variable Neighborhood Search / Simulated Annealing engine for graph conjectures."""

from __future__ import annotations

import math
import random
from dataclasses import dataclass
from typing import Callable

import networkx as nx


@dataclass
class SearchResult:
    best_graph: nx.Graph
    best_fitness: float
    iterations: int
    counterexample_found: bool


def _mutate_toggle_edge(G: nx.Graph, rng: random.Random, keep_connected: bool) -> nx.Graph:
    H = G.copy()
    nodes = list(H.nodes())
    if len(nodes) < 2:
        return H
    u, v = rng.sample(nodes, 2)
    if H.has_edge(u, v):
        H.remove_edge(u, v)
        if keep_connected and not nx.is_connected(H):
            H.add_edge(u, v)
    else:
        H.add_edge(u, v)
    return H


def _mutate_2switch(G: nx.Graph, rng: random.Random, keep_connected: bool) -> nx.Graph:
    """Degree-preserving 2-switch: replace (a,b),(c,d) with (a,c),(b,d)."""
    H = G.copy()
    edges = list(H.edges())
    if len(edges) < 2:
        return H
    for _ in range(10):
        (a, b), (c, d) = rng.sample(edges, 2)
        if len({a, b, c, d}) < 4:
            continue
        if rng.random() < 0.5:
            c, d = d, c
        if not H.has_edge(a, c) and not H.has_edge(b, d):
            H.remove_edge(a, b)
            H.remove_edge(c, d)
            H.add_edge(a, c)
            H.add_edge(b, d)
            if not keep_connected or nx.is_connected(H):
                return H
            H.remove_edge(a, c)
            H.remove_edge(b, d)
            H.add_edge(a, b)
            H.add_edge(c, d)
    return H


def _mutate_rewire_edge(G: nx.Graph, rng: random.Random, keep_connected: bool) -> nx.Graph:
    """Move one endpoint of a random edge to another vertex."""
    H = G.copy()
    edges = list(H.edges())
    nodes = list(H.nodes())
    if not edges or len(nodes) < 3:
        return H
    u, v = rng.choice(edges)
    if rng.random() < 0.5:
        u, v = v, u
    w = rng.choice(nodes)
    if w != u and not H.has_edge(u, w):
        H.remove_edge(u, v)
        H.add_edge(u, w)
        if keep_connected and not nx.is_connected(H):
            return G.copy()
    return H


def run_sa_search(
    initial_graphs: list[nx.Graph],
    fitness_fn: Callable[[nx.Graph], float],
    *,
    seed: int = 42,
    max_iters: int = 5000,
    keep_connected: bool = True,
    degree_preserving: bool = False,
    t_start: float = 0.5,
    t_end: float = 0.005,
) -> SearchResult:
    """
    Maximize fitness_fn(G) via Simulated Annealing + VNS neighborhoods.
    Stops early if fitness_fn(G) > 1e-9 (counterexample found).
    """
    rng = random.Random(seed)
    best_g = max(initial_graphs, key=fitness_fn).copy()
    best_f = fitness_fn(best_g)
    if best_f > 1e-9:
        return SearchResult(best_g, best_f, 0, True)

    curr_g = rng.choice(initial_graphs).copy()
    curr_f = fitness_fn(curr_g)

    moves = (
        [_mutate_2switch]
        if degree_preserving
        else [_mutate_toggle_edge, _mutate_rewire_edge, _mutate_2switch]
    )

    for step in range(1, max_iters + 1):
        temp = t_start * ((t_end / t_start) ** (step / max_iters))
        move = rng.choice(moves)
        cand_g = move(curr_g, rng, keep_connected)
        cand_f = fitness_fn(cand_g)

        delta = cand_f - curr_f
        if delta >= 0 or rng.random() < math.exp(delta / max(temp, 1e-9)):
            curr_g, curr_f = cand_g, cand_f
            if curr_f > best_f:
                best_g, best_f = curr_g.copy(), curr_f
                if best_f > 1e-9:
                    return SearchResult(best_g, best_f, step, True)

    return SearchResult(best_g, best_f, max_iters, False)
