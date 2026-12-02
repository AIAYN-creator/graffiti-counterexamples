# TXG-2023 — Minimum maximal matching vs. harmonic index

**Status:** REFUTED in literature (checked 2026-12-02) — kept as Lean 4 warm-up certificate

## Literature Update (2026)
- Refuted by T. Bıyıkoğlu (*MATCH Commun. Math. Comput. Chem.* 96(3), 1097–1099, 2026) and `arXiv:2606.15761` (June 2026), which proved $n = 9$ is the minimum counterexample order (e.g., Friendship graph $F_4 = 4K_2 \vee K_1$: $n = 9$, $m = 12$, $\mu^*(F_4) = 4 > H(F_4) = 18/5 = 3.6$).

## Statement
If $G$ is a nontrivial connected graph, then
$$\mu^*(G) \le H(G),$$
and the bound is sharp.

## Graph class
Simple, finite, connected, $n \ge 2$.

## Invariant definitions
- $\mu^*(G)$: minimum size of a maximal matching.
- $H(G) = \sum_{uv \in E} \frac{2}{d(u) + d(v)}$ (harmonic index).

## Source
Davila–Brimkov–Pepper, arXiv:2507.17780 (2025), Conjecture 4 ("Open Since 2023"). Only empirical evidence (335 graphs); no partial theorem is known.

## Attack notes
- For regular graphs, $H(G) = n/2 \ge \mu(G) \ge \mu^*(G)$, so any counterexample **must be irregular**.
- Equality holds on $K_2$, $K_{a,a}$ ($H = a = \mu^*$), and $K_n$ with $n$ even.
- $H$ drops when edges join high-degree vertices; target perturbations of $K_{a,a}$ (asymmetric edges inside one side, pendant vertices forcing large maximal matchings).
