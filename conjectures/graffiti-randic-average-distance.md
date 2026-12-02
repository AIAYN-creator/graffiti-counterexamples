# Graffiti — Randic index vs. average distance

**Status:** OPEN (checked 2026-12-02)

## Statement
For every connected graph $G$,
$$R(G) \ge \bar{\mu}(G).$$

## Graph class
Simple, finite, connected.

## Invariant definitions
- $R(G) = \sum_{uv \in E} (d(u) d(v))^{-1/2}$ (Randic index).
- $\bar{\mu}(G) = \frac{1}{\binom{n}{2}} \sum_{u < v} \mathrm{dist}(u, v)$ (average distance).

## Source
Fajtlowicz (1988). See arXiv:0906.5230. Proved for trees, unicyclic graphs, and dense/almost-all regimes; uncovered region is sparse graphs with many cycles and unequal degrees.
