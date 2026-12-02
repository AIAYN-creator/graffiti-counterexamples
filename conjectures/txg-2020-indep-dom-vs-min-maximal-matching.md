# TXG-2020 — Independent domination vs. minimum maximal matching in regular graphs

**Status:** OPEN for $r \ge 4$; REFUTED for $r = 3$ (checked 2026-12-02)

## Literature Update (2026)
- **$r = 3$ (Refuted):** Afrasyab (`arXiv:2609.10783`, Sept 2026) refuted $\gamma \le \gamma_e$ (and thus $i \le \mu^*$) with a 50-vertex connected cubic graph ($\gamma = i = 16$, $\mu^* = 15$, $k = 15$ in the `(3,B2)-CNF` family; also citing Zenodo `doi:10.5281/zenodo.21852504`).
- **$r \ge 4$ (OPEN):** Gupta (`arXiv:2608.22498`, Aug 2026) proved $\gamma \le \gamma_e$ for $\Delta \ge 7$ (and $\Delta = 4$ up to $n \le 37$), and explicitly notes that **$i \le \mu^*$ remains OPEN for all $r \ge 4$** (and $r = 4, 5, 6$ for $\gamma \le \mu^*$). Target: **$r = 4$**, `(4,B3)-CNF` family ($|U| = 3k/2$, $n = 7k/2$, $\mu^* = 2n/7$, $k \ge 12$).

## Statement
If $G$ is an $r$-regular graph with $r > 0$, then
$$i(G) \le \mu^*(G),$$
and the bound is sharp.
(The case $r \le 2$ is trivial, so the problem is open for $r \ge 3$.)

## Graph class
Simple, finite, $r$-regular, $r \ge 3$ (connected in the formal version).
Regularity is needed: the inequality fails for double stars.

## Invariant definitions
- $i(G)$: independent domination number = minimum size of an independent set $S$ such that every vertex outside $S$ has a neighbour in $S$ (= minimum size of a maximal independent set).
- $\mu^*(G)$: minimum size of a maximal matching (= edge domination number $\gamma'(G)$). Equivalent form: $\mu^*(G) = i(L(G))$, where $L(G)$ is the line graph.

## Source
Davila, Brimkov, Pepper, *"In Reverie Together: Ten Years of Mathematical Discovery with a Machine Collaborator"*, arXiv:2507.17780 (2025), Conjecture 3 ("Open Since 2020").
Analogue already proved: $\alpha(G) \le \mu(G)$ for regular $G$ (Caro–Davila–Pepper 2022).

## Attack notes
- Equality holds for $K_{3,3}$, Petersen, dodecahedron, Desargues, prisms $C_3 \square K_2, C_5 \square K_2, C_6 \square K_2$, Möbius ladders $M_6, M_8, M_{14}$, and ~22% of random connected cubic graphs on 10–20 vertices.
- Cubic extremal family ($\mu^* = 3n/10$, $n = 10k/3$): $M$ is an induced matching, $U = V \setminus V(M)$ is independent, each vertex of $M$ has 2 neighbors in $U$. Corresponds 1-to-1 with `(3,B2)-CNF` formulas.
- A counterexample in this family requires an **unsatisfiable** `(3,B2)-CNF` instance where **no** independent dominating set of size $\le k$ exists even when using vertices of $U$.
