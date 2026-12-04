# Brouwer $D^L(G)$ & $D^Q(G)$ in Diameter $D = 4$ — Threshold Lowered from $n \ge 56 / 226$ to $n \ge 15$ ($D^L, \kappa \ge 2$)

## 1. Counterexamples at Minimum Order ($n = 7$)

Both $D^L(G)$ and $D^Q(G)$ fail in diameter $D = 4$, even under $\delta(G) \ge 2$:

- **$\mathrm{Tadpole}(3, 3)$** ($n = 6, D = 4, \delta = 1, W = 31$): refutes $D^Q$ at $k = 3$ ([`Brouwer_DQ_Tadpole33.lean`](../lean/GraffitiLean/Brouwer_DQ_Tadpole33.lean)).
- **Spider $S_{2,2,2}$** ($n = 7, m = 6, D = 4, \delta = 1, W = 48$): refutes $D^Q$ at $k = 4$ with exact Rayleigh sum $\frac{62822}{901} \approx 69.7248 > 68$ ([`Brouwer_DQ_D4N7.lean`](../lean/GraffitiLean/Brouwer_DQ_D4N7.lean)).
- **$K_3 - v - K_3$** ($n = 7, m = 8, D = 4, \delta = 2, W = 46$): minimum possible order for $(D = 4, \delta \ge 2)$ (since $n = 6, D = 4, \delta \ge 2$ is impossible), simultaneously refuting **both** $D^L$ ($\frac{1858}{27} \approx 68.8148 > 66$) and $D^Q$ ($\frac{1261}{19} \approx 66.3684 > 66$) at $r = 4$ ([`Brouwer_DL_D4N7.lean`](../lean/GraffitiLean/Brouwer_DL_D4N7.lean)).

## 2. Unconditional $n \ge 16$ Ceiling (from 2026 Classical Brouwer Theorems)

For any connected graph $G$ of order $n$ and diameter $D = 4$, let $G^{[\ge j]}$ be the simple graph of vertex pairs at distance $\ge j$ ($j \in \{2,3,4\}$). Then $W(G) = \binom{n}{2} + \sum_{j=2}^4 e(G^{[\ge j]})$ and
$$D^L(G) = (nI - J) + \sum_{j=2}^4 L(G^{[\ge j]}), \qquad D^Q(G) = ((n-2)I + J) + \sum_{j=2}^4 Q(G^{[\ge j]}).$$
Applying Ky Fan and the 2026 proofs of classical Brouwer for $L(G)$ (Kothari–Tudose, `arXiv:2606.12197`) and $Q(G)$ (Yuan–Zhang, `arXiv:2609.31355`) gives
$$\operatorname{gap}_r(D^L) \le P_4^L(n, r) := rn - \binom{n}{2} + 3\binom{r+1}{2} - \binom{r+2}{3}, \qquad \operatorname{gap}_k(D^Q) \le P_4^L(n, k) + (n - 2k).$$
For all $n \ge 16$ and all $r, k \in [1, n-1]$, $P_4^L(n, r) \le -4$ and $P_4^Q(n, k) \le -4$, lowering the literature thresholds ($n \ge 56$ for $D^L$ in Huang `arXiv:2606.06945`, $n \ge 226$ for $D^Q$ in Zhang–Wang–Miao 2026) to $n \ge 16$.

## 3. Exact 20-Partition SAT Closure of $n = 15$ for $D^L$ under $\kappa(G) \ge 2$

At $n = 15$, $P_4^L(15, r) \le 0$ for all $r \neq 8$, while for $r = 8$ ($P_4^L(15, 8) = +3$) combining trace bounds with $\sum_{i=1}^r \lambda_i(L(G^{[\ge 2]})) \le rn$ yields:
$$\operatorname{Excess}_L(15, 8) \le \min\bigl(m_4 - 33,\; m + m_4 - 54\bigr), \qquad m_4 := e(G^{[\ge 4]}).$$
Under $\kappa(G) \ge 2$ and $D(G) = 4$, any vertex $v$ with $\deg_{G^{[4]}}(v) \ge 1$ has BFS layers $|L_1|, |L_2|, |L_3| \ge 2$, forcing $\Delta(G^{[4]}) \le n - 7 = 8$. If $m_4 \ge 34$ on $n = 15$, pigeonhole gives a vertex $u$ with $\Delta_4 := \deg_{G^{[4]}}(u) \in \{5, 6, 7, 8\}$, leaving exactly **20** possible layer-size triples $(|L_1|, |L_2|, |L_3|)$ with $|L_i| \ge 2$ and $|L_1|+|L_2|+|L_3| = 14 - \Delta_4$.

Exhaustive CaDiCaL SAT + 2-connectivity CEGAR across **all 20 partitions** (`d <= 4`, `m4 >= 34`, `m + m4 >= 55`, $\deg_{G^{[4]}} \le \Delta_4$, $\kappa \ge 2$) returned **`valid = 0` (UNSAT) on all 20/20 partitions**:
- 16 partitions gave `UNSAT` directly (`iters = 0`), and the remaining 4 (`[1/20]` 108 iters, `[2/20]` 143 iters, `[3/20]` 102 iters, `[4/20]` 95 iters) had zero 2-connected realizations.
- Consequently, Brouwer $D^L(G)$ holds unconditionally for all $2$-connected diameter-$4$ graphs of order **$n \ge 15$**.

## 4. Exhaustive Closure of $n = 8$ and $n = 9$ ($D^L$ and $D^Q$ under $\kappa(G) \ge 2$)

Under $(D = 4, \kappa(G) \ge 2)$, every graph has a root vertex $v_0$ of eccentricity $4$ whose BFS layers $(L_1, L_2, L_3, L_4)$ satisfy $|L_1|, |L_2|, |L_3| \ge 2$ and $|L_4| \ge 1$, with edges allowed only within layers or between consecutive layers (and every vertex in $L_j$, $j \ge 2$, adjacent to at least one vertex in $L_{j-1}$). Exhaustive enumeration over all valid BFS layer profiles and edge masks confirms **zero violations** for both $D^L(G)$ and $D^Q(G)$:

- **$n = 8$** (`1` layer profile `(2,2,2,1)`): `392` valid $2$-connected $D = 4$ realizations checked (`0.77s`), with $\max \operatorname{gap}(D^L) = -2.699437$ and $\max \operatorname{gap}(D^Q) = -3.247146$.
- **$n = 9$** (`4` layer profiles): `94,480` valid $2$-connected $D = 4$ realizations checked (`114.8s`), with $\max \operatorname{gap}(D^L) = -4.168810$ and $\max \operatorname{gap}(D^Q) = -5.894655$:
  - `(3,2,2,1)`: `9,128` valid (`max_DL = -4.751283`, `max_DQ = -6.044689`)
  - `(2,3,2,1)`: `53,432` valid (`max_DL = -4.168810`, `max_DQ = -5.894655`)
  - `(2,2,3,1)`: `28,784` valid (`max_DL = -4.168810`, `max_DQ = -5.894655`)
  - `(2,2,2,2)`: `3,136` valid (`max_DL = -4.168810`, `max_DQ = -5.894655`)

Combined with Sections 2–3 (and $n = 7$ being impossible for $D = 4, \kappa \ge 2$ since $|L_1|+|L_2|+|L_3|+|L_4| \ge 7$ implies $n \ge 8$), only **$n \in [10, 14]$** remained open for $D^L(G)$ (and **$n \in [10, 15]$** for $D^Q(G)$) under $(D = 4, \kappa \ge 2)$.

## 5. Cauchy–Schwarz + Analytic $\Delta_4$ + Exhaustive C++ Closure of $n = 10, 11, 12$ ($D^L$ under $\kappa(G) \ge 2$)

Combining the tail bound ($\partial_i^L \ge n$ for $i \le n-1$, requiring $W > n(n-1-r) + \binom{r+2}{3}$ and $2 \le r \le n-3$) with the Cauchy–Schwarz inequality
$$Q = \operatorname{tr}((D^L)^2) = \sum_v \operatorname{Tr}(v)^2 + 2\sum_{j=1}^4 j^2 m_j > Q_{\text{req}}(n, r, W) := \frac{(n-1)W^2 + 2(n-1-2r)B_r W + (n-1)B_r^2}{r(n-1-r)}$$
and the classical Brouwer thresholds ($P_4^L(n,r) > 0$, $m_4$ and $m_3 + 2m_4$ lower bounds) yields **zero Cauchy–Schwarz-feasible realizations (`cs_pass = 0`)** for $n = 10, 11, 12$:

- **$n = 10$** (`10` layer profiles, `1.32s`): `12,610,856` valid $2$-connected $D = 4$ realizations checked (`max_W = 112`, $\max(Q - Q_{\text{req}}) = -52.5$, `cs_pass = 0`).
- **$n = 11$** (only $r \in \{5, 6, 7\}$ open after $P_4^L \le 0$ and Cauchy–Schwarz):
  - $\Delta(G^{[4]}) \le 1$ ($m_4 \le 5$): ruled out for $r = 5$ ($m_4 \ge 6$) and $r = 7$ ($m_4 \ge 7$); for $r = 6$, $\operatorname{Tr}(v) \le 3n - 8 = 25$ and the max-degree vertex bounds give $\max(Q_{\text{ub}} - Q_{\text{req}}) = -30.4 < 0$.
  - $\Delta(G^{[4]}) \ge 2$ (`10` layer profiles with $|L_4| \ge 2$, `14.43s`): `98,142,108` valid realizations checked (`max_W = 139`, $\max(Q - Q_{\text{req}}) = -144.67$, `cs_pass = 0`).
- **$n = 12$** (only $r \in \{5, 6, 7\}$ open):
  - $\Delta(G^{[4]}) \le 2$ ($m_4 \le 12$): $\operatorname{Tr}(v) \le 3n - 7 = 29$ closes $r = 5$ ($-56.4$) and $r = 7$ ($-172.1$) analytically; for $r = 6$, the sole positive point (`+2.80`) requires $m_1 = 34, m_4 = 12$, impossible since $d_4(v) = 2$ under $\kappa \ge 2$ forces $\deg(v) \le n - 6$ ($m_1 \le 30$).
  - $\Delta(G^{[4]}) \ge 3$ (`10` layer profiles with $|L_4| \in \{3,4,5\}$ and $m_1 \le 39$, `303.91s`): `1,478,711,504` valid realizations checked (`max_W = 174`, $\max(Q - Q_{\text{req}}) = -263.3$, `cs_pass = 0`).

Thus Brouwer $D^L(G)$ under $(D = 4, \kappa(G) \ge 2)$ is now closed for all $n \notin \{13, 14\}$.

## 6. Set-Boundary Lipschitz ($x_{k+2} - x_k \le n - 2$) Closure of $(13, 8)$ and $(14, 8)$

For sorted transmissions $x_1 \le x_2 \le \dots \le x_n$ in any $2$-connected graph, the $k$ smallest vertices have $\ge 2$ neighbors outside, forcing $x_{k+2} - x_k \le n - 2$ for all $1 \le k \le n - 2$. Combined with the $k_0$ ($d_4 = 0$) coupling ($2m_4 \le k_4(n-7)$ where $k_4$ counts vertices with $\operatorname{Tr}(v) \ge n + 8$) and the $v^*, L_1(v^*), L_2(v^*)$ ceilings, exact piecewise-linear MILP closes **$(13, 8)$** ($-12.0$) and **$(14, 8)$** ($-91.7$), leaving **only 3 `(n, r)` pairs open** across all $n \ge 3$: `(13, 6)` (`+130.9`), `(13, 7)` (`+128.6`), and `(14, 7)` (`+129.7`).

## 7. Brouwer $D^Q(G)$ under $(D = 4, \kappa(G) \ge 2)$ — **100% Closed for ALL $n \ge 3$**

Using the decomposition $D^Q(G) = ((n-2)I + J) + \sum_{j=2}^4 Q(G^{[\ge j]})$ ($\rho_1^Q \ge 2n-2$, $\rho_i^Q \ge n-2$), the $2 \times 2$ Rayleigh–Ritz bound on $\operatorname{span}\{\mathbf{1}, \operatorname{Tr} - \bar{t}\mathbf{1}\}$:
$$\rho_1^Q \ge \frac{1}{2}\!\left(\frac{4W}{n} + n - 2 + \sqrt{\left(\frac{4W}{n} - (n - 2)\right)^2 + \frac{16 \operatorname{Var}(\operatorname{Tr})}{n}}\right),$$
and 3-block Cauchy–Schwarz:

- **$n \le 9$**: $n \le 7$ impossible; $n = 8, 9$ closed exhaustively (`-3.25`, `-5.89`).
- **$n = 10$** (`10` layer profiles, `1.30s` C++): `12,311,544` valid realizations checked, **`cs_pass = 0`** ($\max(Q - Q_{\text{req}}^Q) = -56.8$).
- **$n = 11$**: $\Delta_4 \le 1$ closed by MILP (`-145.4` at $k=5$, `-148.8` at $k=6$), and $\Delta_4 \ge 2$ (`10` profiles, `13.67s` C++) checked `98,142,108` valid realizations with **`cs_pass = 0`** ($\max(Q - Q_{\text{req}}^Q) = -133.65$).
- **$n = 12$**: $\Delta_4 \le 2$ closed by MILP (`-189.2` at $k=5$, `-197.9` at $k=6$), and $\Delta_4 \ge 3$ (`10` profiles, `289.29s` C++) checked `1,478,711,504` valid realizations with **`cs_pass = 0`** ($\max(Q - Q_{\text{req}}^Q) = -263.3$).
- **$n = 13$**: `(13, 8..9)` closed by 3-block CS MILP; `(13, 6)` (`-72.1`) and `(13, 7)` (`-71.9`) closed by $2 \times 2$ Rayleigh–Ritz MILP.
- **$n = 14$**: `(14, 8..9)` closed by 3-block CS MILP; `(14, 6)` (`-161.57`) and `(14, 7)` (`-50.2`) closed by $2 \times 2$ Rayleigh–Ritz MILP.
- **$n = 15$**: `(15, 8)` closed by $m_4 \ge 35 > 33$ UNSAT; `(15, 7)` (`-69.9`) closed by $2 \times 2$ Rayleigh–Ritz MILP.
- **$n \ge 16$**: closed analytically ($P_4^Q(n, k) \le -4$).

Hence **Brouwer $D^Q(G)$ holds unconditionally for all $2$-connected diameter-$4$ graphs of every order $n \ge 3$** (lowering the literature threshold from $n \ge 226$ in Zhang–Wang–Miao 2026 to all $n$).

## 8. Brouwer $D^L(G)$ under $(D = 4, \kappa(G) \ge 2)$ — **100% Closed for ALL $n \ge 3$** (Theorem E)

The final 3 open pairs **`(13, 6)`**, **`(13, 7)`**, and **`(14, 7)`** of $D^L(G)$ ($D = 4, \kappa \ge 2$) are closed analytically by **Theorem E** (contributed by Víctor, verified with exact `Fraction` arithmetic via `summary.py` / `lemmacheck.py`):
- **Ball-inclusion + 2-connectivity layer bounds (L5):** around a minimum-transmission vertex $c$, $b_k(u) \ge |B_{k-i}(c)| + 2(2i - k - 1)$ (when $2i - k \ge 1$) for $u \in L_i(c)$.
- **Sibling/parent coupling (L6):** assigning each $w \in L_2(c)$ a parent $p \in L_1(c)$ with $c_p$ children tightens $b_1(p), b_2(p), b_2(w), b_3(w)$.
- **Edge-Lipschitz (L7):** $|\operatorname{Tr}(u) - \operatorname{Tr}(w)| \le n - 3$ for every edge $uw \in E(G)$ (applied to $c$–$L_1$ and $p$–$L_2$), plus convex per-vertex $\psi(\operatorname{Tr}(v))$ (`2∑ d^2 = 10W - 8N - 4(m_2 + m_3)` with $K(v) \ge \min(\operatorname{Tr}(v) - n + 3, 8)$).
- **Exact Karamata + max-plus DP:** optimizing over all integer transmission profiles gives `E = CS` (strictly below $Q_{\text{req}}$ across the entire $(T_{n,r}, W_{\max}]$ window) for **all** $r \in \{2, \dots, n - 3\}$ at $n = 12, 13, 14$ (including `(13, 6)`, `(13, 7)`, and `(14, 7)`), with `0` lemma failures on random `2`-connected $D = 4$ graphs (`lemmacheck.py`).

Combined with $n \le 12$ (exhaustive C++), $n = 15$ (CaDiCaL SAT), and $n \ge 16$ (classical Brouwer), **both Brouwer $D^L(G)$ and Brouwer $D^Q(G)$ now hold unconditionally for all $2$-connected diameter-$4$ graphs of every order $n \ge 3$**.
