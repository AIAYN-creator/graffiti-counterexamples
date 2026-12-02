# Graph Invariants Reference

Central reference for the exact mathematical definitions used across `search/` and `lean/` in this repository, to prevent subtle convention mismatches with the literature. All graphs $G = (V, E)$ are finite, simple, and undirected with $n = |V|$ and $m = |E|$.

---

## Independence, Matching & Domination

| Symbol | Name | Exact Definition | Implementation |
| --- | --- | --- | --- |
| $\alpha(G)$ | Independence number | Maximum size of a pairwise non-adjacent vertex set $S \subseteq V$. | [`graph_invariants.py`](search/graph_invariants.py) (`independence_number`) |
| $i(G)$ | Independent domination number | Minimum size of a maximal independent set $S \subseteq V$ (equivalently, minimum dominating set that is independent). | [`txg2020_search.py`](search/txg2020_search.py) |
| $\mu(G)$ | Matching number | Maximum size of a pairwise disjoint edge set $M \subseteq E$. | [`graph_invariants.py`](search/graph_invariants.py) (`matching_number`) |
| $\mu^*(G)$ | Min-maximal matching number | Minimum size of a maximal matching $M \subseteq E$; equivalently $i(L(G))$. | [`txg2020_search.py`](search/txg2020_search.py) (`min_maximal_matching_number`) |
| $\gamma(G)$ | Domination number | Minimum size of $S \subseteq V$ such that every $v \in V \setminus S$ has a neighbor in $S$. | [`graph_invariants.py`](search/graph_invariants.py) (`domination_number`) |
| $\tilde{\gamma}_c(G)$ | Outer-connected domination number | Minimum size of a dominating set $S \subseteq V$ such that $G[V \setminus S]$ is connected (or empty). Note $\gamma(G) \le \tilde{\gamma}_c(G)$. | [`AGF_CliqueCorona8.lean`](lean/GraffitiLean/AGF_CliqueCorona8.lean) |

---

## Degree-Sequence & Forcing Invariants

| Symbol | Name | Exact Definition | Implementation |
| --- | --- | --- | --- |
| $a(G)$ | Annihilation number | Maximum $k$ such that the sum of the $k$ smallest vertex degrees is at most $m$. | [`graph_invariants.py`](search/graph_invariants.py) (`annihilation_number`) |
| $R(G)$ | Havel–Hakimi residue | Number of zeros remaining after iteratively deleting the largest degree $d$ and decrementing the next $d$ largest degrees until all degrees are $0$. | [`graph_invariants.py`](search/graph_invariants.py) (`havel_hakimi_residue`) |
| $s(G)$ | Slater number | Minimum $k$ such that $k + \sum_{i=1}^k d_i \ge n$, where $d_1 \ge d_2 \ge \dots \ge d_n$ is the non-increasing degree sequence. | [`agf_sweep_forcing.py`](search/agf_sweep_forcing.py) (`slater_number`) |
| $Z(G)$ | Zero forcing number | Minimum size of an initial filled vertex set that fills $V$ under the color-change rule (a filled vertex with exactly one unfilled neighbor forces that neighbor). | [`graph_invariants.py`](search/graph_invariants.py) (`zero_forcing_number`) |
| $\theta(G)$ | Clique cover number | Minimum number of cliques partitioning $V(G)$; equivalently $\chi(\overline{G})$. | [`AGF_P26.lean`](lean/GraffitiLean/AGF_P26.lean), [`AGF_P37.lean`](lean/GraffitiLean/AGF_P37.lean) |

---

## Distance & Connectivity Invariants (Connected Graphs, $n \ge 2$)

| Symbol | Name | Exact Definition | Implementation |
| --- | --- | --- | --- |
| $\mathrm{rad}(G)$ | Radius | $\min_{u \in V} \max_{v \in V} d_G(u, v)$. | [`graph_invariants.py`](search/graph_invariants.py) (`eccentricity_stats`) |
| $\mathrm{diam}(G)$ | Diameter ($D$) | $\max_{u,v \in V} d_G(u, v)$. | [`graph_invariants.py`](search/graph_invariants.py) (`eccentricity_stats`) |
| $\pi(G)$ | Proximity | $\min_{u \in V} \frac{1}{n-1}\sum_{v \neq u} d_G(u, v)$. | [`graph_invariants.py`](search/graph_invariants.py) (`proximity_and_remoteness`) |
| $\rho(G)$ | Remoteness | $\max_{u \in V} \frac{1}{n-1}\sum_{v \neq u} d_G(u, v)$. | [`graph_invariants.py`](search/graph_invariants.py) (`proximity_and_remoteness`) |
| $W(G)$ | Wiener index | $\sum_{\{u,v\} \subseteq V} d_G(u, v) = \frac{1}{2}\sum_{u,v \in V} d_G(u, v)$. | [`brouwer_suite.py`](search/brouwer_suite.py) |

---

## Topological & Spectral Invariants

| Symbol | Name | Exact Definition | Implementation |
| --- | --- | --- | --- |
| $H(G)$ | Harmonic index | $\sum_{uv \in E} \frac{2}{\deg(u) + \deg(v)}$. | [`txg2023_search.py`](search/txg2023_search.py) (`harmonic_index`) |
| $R(G)$ | Randić index | $\sum_{uv \in E} \frac{1}{\sqrt{\deg(u)\deg(v)}}$ (context distinguishes Randić index from Havel–Hakimi residue $R(G)$). | [`graph_invariants.py`](search/graph_invariants.py) (`randic_index`) |
| $\partial_i^L(G)$ | Distance Laplacian eigenvalues | Eigenvalues $\partial_1^L \ge \dots \ge \partial_n^L = 0$ of $D^L(G) = \mathrm{Tr}(G) - D(G)$, where $\mathrm{Tr}(G)_{uu} = \sum_v d_G(u, v)$. | [`brouwer_dist_lap_sa.py`](search/brouwer_dist_lap_sa.py) |
| $\rho_i^Q(G)$ | Distance signless Laplacian eigenvalues | Eigenvalues $\rho_1^Q \ge \dots \ge \rho_n^Q$ of $D^Q(G) = \mathrm{Tr}(G) + D(G)$. | [`brouwer_dq_d3_mckay.py`](search/brouwer_dq_d3_mckay.py) |
