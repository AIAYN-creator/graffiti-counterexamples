"""Exact U-blocking lemma SAT checker and (4,B3)-CNF search for TXG-2020 (r = 4)."""

from __future__ import annotations

import argparse
import json
import random

import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Glucose4

from txg2020_search import independent_domination_number


def clauses_to_regular_graph(k: int, clauses: list[tuple[int, ...] | list[int]]) -> nx.Graph:
    """
    Build the extremal regular graph for a (r, B_{r-1})-CNF:
      - k matching edges (v_j^+, v_j^-) for j = 1..k
      - |clauses| vertices in U connected to their literals.
    """
    G = nx.Graph()
    for j in range(k):
        G.add_edge(j, k + j)
    for ci, cl in enumerate(clauses):
        u = 2 * k + ci
        for lit in cl:
            node = (lit - 1) if lit > 0 else (k + (-lit - 1))
            G.add_edge(u, node)
    return G


def has_indep_dom_le_k_lemma(k: int, clauses: list[tuple[int, ...] | list[int]]) -> bool:
    """
    Exact U-blocking lemma (Claude):
    For any graph from a (r, B_{r-1})-CNF (M induced, U independent),
    i(G) <= k  <=>  exists partial sigma: vars -> {+, -, bot} such that
      (a) #falsified + #(non-bot vars) <= k  (equivalently #falsified <= #bot)
      (b) every bot variable has both +j and -j in at least one falsified clause.
    """
    c = len(clauses)
    # Variable IDs (1-indexed):
    # p_j: 1..k, q_j: k+1..2k, b_j: 2k+1..3k, f_a: 3k+1..3k+c
    def p(j: int) -> int: return j
    def q(j: int) -> int: return k + j
    def b(j: int) -> int: return 2 * k + j
    def f(a: int) -> int: return 3 * k + 1 + a

    sat_clauses: list[list[int]] = []
    pos_occ: dict[int, list[int]] = {j: [] for j in range(1, k + 1)}
    neg_occ: dict[int, list[int]] = {j: [] for j in range(1, k + 1)}

    for j in range(1, k + 1):
        # Exactly one of {p_j, q_j, b_j}
        sat_clauses.append([p(j), q(j), b(j)])
        sat_clauses.append([-p(j), -q(j)])
        sat_clauses.append([-p(j), -b(j)])
        sat_clauses.append([-q(j), -b(j)])

    for a, cl in enumerate(clauses):
        fa = f(a)
        lit_vars = []
        for lit in cl:
            j = abs(lit)
            v = p(j) if lit > 0 else q(j)
            lit_vars.append(v)
            sat_clauses.append([-fa, -v])  # f_a => all literals false
            if lit > 0:
                pos_occ[j].append(fa)
            else:
                neg_occ[j].append(fa)
        # All literals false => f_a
        sat_clauses.append(lit_vars + [fa])

    # Condition (b): b_j => at least one falsified clause with +j, and one with -j
    for j in range(1, k + 1):
        sat_clauses.append([-b(j)] + pos_occ[j])
        sat_clauses.append([-b(j)] + neg_occ[j])

    # Condition (a): sum_{j} (p_j + q_j) + sum_{a} f_a <= k
    cost_lits = [p(j) for j in range(1, k + 1)] + [q(j) for j in range(1, k + 1)] + [f(a) for a in range(c)]
    top_id = 3 * k + c
    card = CardEnc.atmost(lits=cost_lits, bound=k, top_id=top_id)
    sat_clauses.extend(card.clauses)

    with Glucose4(bootstrap_with=sat_clauses) as solver:
        return solver.solve()


def random_4b3_clauses(k: int, rng: random.Random) -> list[list[int]]:
    """
    Generate a random (4,B3)-CNF with k even variables and 3k/2 clauses of size 4.
    Each variable appears 3 times positively and 3 times negatively -> 4-regular graph on 7k/2 vertices.
    """
    assert k % 2 == 0 and k >= 6, "k must be even and >= 6"
    c = (3 * k) // 2
    for _ in range(200):
        clauses: list[list[int]] = [[] for _ in range(c)]
        lits = []
        for v in range(1, k + 1):
            lits.extend([v, v, v, -v, -v, -v])
        rng.shuffle(lits)
        # Place literals greedily into clauses that don't already contain abs(lit)
        ok = True
        for lit in lits:
            candidates = [i for i in range(c) if len(clauses[i]) < 4 and all(abs(x) != abs(lit) for x in clauses[i])]
            if not candidates:
                ok = False
                break
            # Prefer emptier clauses to avoid getting stuck
            min_len = min(len(clauses[i]) for i in candidates)
            best = [i for i in candidates if len(clauses[i]) == min_len]
            clauses[rng.choice(best)].append(lit)
        if ok and all(len(cl) == 4 for cl in clauses):
            return clauses
    raise RuntimeError("Failed to sample valid (4,B3)-CNF")


# Afrasyab (arXiv:2609.10783) 50-vertex cubic counterexample (k=15, |U|=20)
AFRASYAB_K15 = [
    (1, 9, -11), (-4, -10, -13), (1, -9, -14), (2, 6, 14), (-5, -6, 15),
    (2, -3, 15), (3, 5, -9), (-6, -12, -15), (-1, 5, -11), (4, -7, -15),
    (-2, 8, -12), (3, 9, 11), (-4, -8, 10), (7, -8, 13), (4, 7, -13),
    (-2, -7, 14), (-3, 11, -14), (8, 10, 12), (-10, 12, 13), (-1, -5, 6),
]


def verify_lemma() -> None:
    # 1. Check Afrasyab k=15
    G15 = clauses_to_regular_graph(15, AFRASYAB_K15)
    assert nx.is_connected(G15) and {d for _, d in G15.degree()} == {3}
    res_lemma_15 = has_indep_dom_le_k_lemma(15, AFRASYAB_K15)
    print(f"Afrasyab k=15 (n=50): has_indep_dom_le_k_lemma = {res_lemma_15} (expected False)")
    assert not res_lemma_15

    # 2. Cross-check 20 random (4,B3)-CNFs at k=6 (n=21) against brute-force SAT i(G)
    rng = random.Random(123)
    for trial in range(20):
        cl = random_4b3_clauses(6, rng)
        G = clauses_to_regular_graph(6, cl)
        iv = independent_domination_number(G)
        lemma_ans = has_indep_dom_le_k_lemma(6, cl)
        assert lemma_ans == (iv <= 6), f"Mismatch on trial {trial}: iv={iv}, lemma={lemma_ans}"
    print("Cross-check passed: 20/20 random (4,B3)-CNFs at k=6 matched exact i(G) <= k.")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true", help="Run lemma cross-checks")
    args = parser.parse_args()
    if args.verify:
        verify_lemma()


if __name__ == "__main__":
    main()
