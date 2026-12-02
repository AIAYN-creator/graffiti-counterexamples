# Graffiti / AGX — Randic index vs. radius

**Status:** OPEN (checked 2026-12-02)

## Statement
- Weak (Fajtlowicz, Graffiti 1988): For every connected graph $G$, $R(G) \ge r(G) - 1$.
- Strong (Caporossi–Hansen, AutoGraphiX): $R(G) \ge r(G)$ for every connected $G$ except even paths.

## Graph class
Simple, finite, connected.

## Invariant definitions
- $R(G) = \sum_{uv \in E} (d(u) d(v))^{-1/2}$ (Randic index).
- $r(G) = \min_v \max_u \mathrm{dist}(u, v)$ (radius).

## Source
Fajtlowicz (1988); Caporossi & Hansen (AGX). See arXiv:1210.2543.
Proved for trees, unicyclic, bicyclic, tricyclic, and cyclomatic number 4.
