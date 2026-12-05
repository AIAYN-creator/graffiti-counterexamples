# Brouwer $D^L(G)$ & $D^Q(G)$ in Diameter $D = 5$ — Counterexamples at $n = 8$ and $\kappa(G) \ge 2$ Closures

## 1. Counterexamples at Minimum Order for $\delta(G) \ge 2$ ($n = 8$)

Both $D^L(G)$ and $D^Q(G)$ fail in diameter $D = 5$ under $\delta(G) \ge 2$ (with $\kappa(G) = 1$):

- **$K_3 - u - v - K_3$** ($n = 8, m = 9, D = 5, \delta = 2, W = 72$): simultaneously refutes **both** $D^L(G)$ ($\ge 113.0471 > 107$) and $D^Q(G)$ ($\ge 110.3647 > 107$) at $r = 5$, end-to-end verified in Lean 4 + Mathlib ([`Brouwer_DL_D5N8.lean`](../lean_spectral/LeanSpectral/Spectral/Brouwer_DL_D5N8.lean)).

## 2. Unconditional $n \ge 21$ ($D^L$) and $n \ge 22$ ($D^Q$) Ceiling

Using $D^L(G) = (nI - J) + \sum_{j=2}^5 L(G^{[\ge j]})$ and $W(G) = \binom{n}{2} + \sum_{j=2}^5 e(G^{[\ge j]})$, Ky Fan and the 2026 classical Brouwer theorems (`arXiv:2606.12197`, `arXiv:2609.31355`) yield:
$$P_5^L(n, r) := rn - \binom{n}{2} + 4\binom{r+1}{2} - \binom{r+2}{3}, \qquad P_5^Q(n, k) := P_5^L(n, k) + (n - 2k).$$
- For all $n \ge 21$ and $1 \le r \le n - 1$, $P_5^L(n, r) \le 0$ (equality at $n = 21, r = 10$).
- For all $n \ge 22$ and $1 \le k \le n - 1$, $P_5^Q(n, k) \le -9 < 0$.

## 3. Structural Reductions under $\kappa(G) \ge 2$ ($n \in [9, 20]$)

Under $(D = 5, \kappa(G) \ge 2)$:
- **Order $n = 9$ is empty:** a vertex of eccentricity $5$ has BFS layers $|L_1|, |L_2|, |L_3|, |L_4| \ge 2$ and $|L_5| \ge 1$, forcing $n \ge 10$.
- **Transmission & Wiener bounds:** $\operatorname{Tr}(v) \le 2(1+2+3+4) + 5(n - 9) = 5n - 25$ ($n \ge 10$), so $W \le \frac{n(5n - 25)}{2}$ (strictly stronger than Plesník's $\frac{n^3}{8}$ for all $n > 10$ by $\frac{n(n-10)^2}{8}$).
- **Tail + Gershgorin pruning:** $\partial_i^L \ge n$ ($i \le n-1$) requires $W > n(n - 1 - r) + \binom{r+2}{3}$, ruling out $r = 1$ (since $\partial_1^L \le 10n - 50 < (n-1)^2 + 1$) and high $r$ (down to $r \le 14$ at $n = 20$), leaving $61$ surviving $(n, r)$ pairs in $10 \le n \le 20$ when combined with $P_5^L(n, r) > 0$.
- **Cauchy–Schwarz inequality:**
  $$Q = \sum_v \operatorname{Tr}(v)^2 + 8W - 4n(n-1) + 2(m_1 + m_3 + 4m_4 + 9m_5) > Q_{\text{req}}(n, r, W) := \frac{(n-1)W^2 + 2(n-1-2r)B_r W + (n-1)B_r^2}{r(n-1-r)}.$$

## 4. Exhaustive Closure of $n = 10, 11, 12$ ($D^L$ under $\kappa(G) \ge 2$)

Exhaustive enumeration over all $2$-connected $D = 5$ BFS layer profiles confirms **zero counterexamples** for $n = 10, 11, 12$:

- **$n = 10$** (`1` profile `(2,2,2,2,1)`): `5,488` valid realizations checked with exact eigenvalues (`1.28s`), $\max \operatorname{gap}(D^L) = -5.000390$, $\max \operatorname{gap}(D^Q) = -6.550786$.
- **$n = 11$** (`5` profiles, `0.29s` C++): `1,372,224` valid realizations checked; `4` profiles had `cs_pass = 0`, and `(2,2,2,2,2)` (`27,440` valid realizations, `8` with `cs_pass > 0`) checked with exact eigenvalues (`8.45s`) gave $\max \operatorname{gap}(D^L) = -6.630781$ and $\max \operatorname{gap}(D^Q) = -9.761108$.
- **$n = 12$** (`15` profiles, `76.51s` C++): `358,438,640` valid realizations checked, **`cs_pass = 0`** (`max_W = 197`, $\max(Q - Q_{\text{req}}) = -72$).

Thus Brouwer $D^L(G)$ under $(D = 5, \kappa(G) \ge 2)$ is closed for $n \le 12$ and $n \ge 21$, leaving $n \in [13, 20]$ open (where multi-core SA on $n \in [13, 16]$ found zero violations, with $\max \operatorname{gap}(D^L) \le -14.88$).

## 5. Analytical Cauchy–Schwarz + $m_5$ Reductions on $n \in [13, 20]$

Combining $P_5^L(n, r) > 0$, the trace bounds $m_5 \ge \binom{r+1}{2} - P_5^L + 1$ and $m_4 + 2m_5 \ge r(r+1) - P_5^L + 1$, the structural $m_5$ bounds ($8m_5 \le 2W - n(n+11) - k_0(\max(4, n-\Delta)-12)$ and $2m_5 \le \max(0, n-7-\Delta) + \Delta\max(0, n-5-\max(4,\Delta)) + (n-1-\Delta)(n-9)$), and the BFS layer transmission ceilings from $v^*$ ($v^*$, $L_1(v^*)$, $L_2(v^*)$) plus $k_0$ ($d_5=0$) coupling closes **all** high-$r$ pairs (`(13, 10)`, `(14, 10..11)`, `(15, 11..12)`, `(16, 11..13)`, `(17, 11..14)`, `(18, 12..15)`, `(19, 12..16)`, `(20, 12..16)`), leaving only the following $r$-ranges open in $n \in [13, 20]$:

- $n = 13$: $r \in \{5, 6, 7, 8\}$
- $n = 14$: $r \in \{6, 7, 8, 9\}$
- $n = 15$: $r \in \{6, 7, 8, 9\}$
- $n = 16$: $r \in \{6, 7, 8, 9, 10\}$
- $n = 17$: $r \in \{7, 8, 9, 10\}$
- $n = 18$: $r \in \{7, 8, 9, 10\}$
- $n = 19$: $r \in \{8, 9, 10, 11\}$
- $n = 20$: $r \in \{9, 10, 11\}$ (with $m_5 \ge 41, 46, 59$, $m_4 + 2m_5 \ge 86, 101, 125$, $\Delta \le 13$, $k_0 \le 10$)

## 6. Turán ($\omega(G^{[5]}) \le \lfloor n/5 \rfloor$) + Lipschitz + Per-Vertex Coupling Closures

Since radius-$2$ closed balls $B_2(u)$ around any $G^{[5]}$-clique are pairwise disjoint of size $\ge 5$ (under $\kappa \ge 2$, proved in Lean 4 via `card_ball_ge` in [`BrouwerGraphBounds.lean`](../lean_spectral/LeanSpectral/BrouwerGraphBounds.lean)), $\omega(G^{[5]}) \le \lfloor n/5 \rfloor$, forcing $m_5 \le \operatorname{ex}(k_5, K_{\lfloor n/5 \rfloor + 1})$ ($K_3$-free for $n \le 14$, $K_4$-free for $15 \le n \le 19$, $K_5$-free for $n = 20$). Combining this with set-boundary Lipschitz ($x_{k+2} - x_k \le n - 2$), per-vertex $\operatorname{Tr}(v) \le 4n - 9 - 3\deg(v) - y_v + d_5(v)$, $\deg(v) + d_5(v) \le n - 7$ ($y_v = 1$), $m_4 \ge k_5$, and $2m_3 \ge n + k_5$ in exact piecewise-linear MILP closes **$(13, 9)$** ($-38.2$), **$(14, 5)$** ($-18.3$), **$(15, 10)$** ($-179.3$), and **$(18, 11)$** ($-277.6$), leaving `32` open $(n, r)$ pairs in $n \in [13, 20]$.

## 7. Theorem E Closure of $n \in \{18, 19, 20\}$ for $D^L(G)$ ($D = 5, \kappa \ge 2$)

Applying Víctor's Theorem E (balls + siblings + edge-Lipschitz $|\operatorname{Tr}(u) - \operatorname{Tr}(w)| \le n - 3$ + exact `Fraction` Karamata/max-plus DP via `summary.py 5 13 20`) closes **all $(n, r)$ pairs for $n = 18, 19, 20$** unconditionally (`E = CS` or `E = cola` across every $r$), and reduces the open $D^L(G)$ pairs in $n \in [13, 17]$ from `32` down to **`13`**:
- $n = 13$: `(13, 6)`, `(13, 7)`, `(13, 8)`
- $n = 14$: `(14, 6)` (`+3.8`), `(14, 7)`, `(14, 8)`, `(14, 9)` (`+2.9`)
- $n = 15$: `(15, 7)`, `(15, 8)`, `(15, 9)`
- $n = 16$: `(16, 8)`, `(16, 9)`
- $n = 17$: `(17, 9)` (`+74.0`)

## 8. Brouwer $D^Q(G)$ under $(D = 5, \kappa(G) \ge 2)$ — Exhaustive $n \le 12$, Analytic + MILP $13 \le n \le 21$, & Asymptotic $n \ge 22$

- **$n \le 9$**: Impossible for $2$-connected diameter-$5$ graphs ($n \ge 10$ required).
- **$n = 10, 11, 12$ (Exhaustive C++ + 3-Block CS / $2\times 2$ Rayleigh–Ritz)**: `359,816,352` valid realizations checked with **`cs_pass = 0`**:
  - $n = 10$: `5,488` valid realizations, $\max(Q - Q_{\text{req}}^Q) = -22.45$, `cs_pass = 0` (`0.05s`).
  - $n = 11$: `1,372,224` valid realizations, $\max(Q - Q_{\text{req}}^Q) = -50.40$, `cs_pass = 0` (`2.94s`).
  - $n = 12$: `358,438,640` valid realizations, $\max(Q - Q_{\text{req}}^Q) = -203.04$, `cs_pass = 0` (`388.49s`).
- **$13 \le n \le 21$ (Analytic $2\times 2$ Rayleigh–Ritz + $\operatorname{ecc}(v^*)$ Dichotomy + Exact One-Hot MILP)**:
  - Combining $2\times 2$ Rayleigh–Ritz ($\rho_{\text{RR}}$), 3-block Cauchy–Schwarz, $2m_3 \ge n + k_5$, Turán $\omega(G^{[5]}) \le \lfloor n/5 \rfloor$, set-boundary Lipschitz ($x_{j+2} - x_j \le n - 2$), edge-Lipschitz ($|\operatorname{Tr}(u) - \operatorname{Tr}(w)| \le n - 3$), $\operatorname{ecc}(v^*) = 3$ vs $\ge 4$ layer bounds, and $\sum_{u \in L_2} (\operatorname{Tr}(u) - (4n - 16))_+ \le m_5$ closes all pairs in $n \in [15, 21]$ plus `(14, 5..6, 8..10)` and `(13, 5, 8..10)` analytically.
  - The final 3 critical points (`(14, 7)`, `(13, 6)`, `(13, 7)`) are certified `< 0` via exact one-hot MILP (`-6.66`, `-10.98`, and `-33.17` with $m_5 \le 9$ at $\Delta = 2, d_3 = 3$ since every $w \in L_3$ has $\ge 1$ neighbor in $L_2$ and $G^{[5]}$ is $K_3$-free).
- **$n \ge 22$**: $P_5^Q(n, k) \le -9 < 0$ for all $1 \le k \le n - 1$, proved unconditionally in Lean 4 (`P5Q_le` in [`BrouwerD5Asymptotic.lean`](../lean_spectral/LeanSpectral/BrouwerD5Asymptotic.lean)).

### Formal Analytic Proof Chain for $D^Q(G)$ ($D = 5, \kappa(G) \ge 2, n \ge 13$)

1. **Lemma 1 (2×2 Rayleigh–Ritz & 3-block Cauchy–Schwarz).** Let $\bar{t} = 2W/n$ and $\sigma^2 = \frac{1}{n}\sum_v (\operatorname{Tr}(v) - \bar{t})^2$. For $\mathbf{z} = \operatorname{Tr} - \bar{t}\mathbf{1}$: if $\mathbf{z} = \mathbf{0}$, $\rho_1 \ge 2\bar{t} = \rho_{\text{RR}}$; if $\mathbf{z} \neq \mathbf{0}$, projecting $D^Q \succeq 0$ onto $\operatorname{span}(\mathbf{1}, \mathbf{z})$ yields $\rho_1 \ge \rho_{\text{RR}} := \bar{t} + \sqrt{\bar{t}^2 + 4\sigma^2}$. Moreover, for any $x_0 \le \rho_1$ satisfying both monotonicity guards $x_0 \ge (W + B_k)/k$ and $(n - 1)(W + B_k) \ge 2(k - 1)W + (n - k)x_0$, $x_0^2 + \frac{(W + B_k - x_0)^2}{k - 1} + \frac{(W - B_k)^2}{n - k} \ge M_2 = \operatorname{tr}((D^Q)^2)$ implies $S_k(D^Q) \le W + B_k$.
2. **Lemma 2 (Moments, Layer-3 Bound & Turán).** $2\sum_{u<v} d(u,v)^2 = 12W - 8n(n-1) + 6(m_1 + m_5) - 2m_3$; since $\operatorname{rad}(G) \ge 3$ and $\kappa(G) \ge 2$, $2m_3 \ge n + k_5$; and disjoint $B_2(u)$ balls of size $\ge 5$ give $\omega(G^{[5]}) \le \lfloor n/5 \rfloor$.
3. **Lemma 3 (Edge-Lipschitz & Ordered Ramp).** Under $\delta(G) \ge 2$, $|\operatorname{Tr}(u) - \operatorname{Tr}(w)| \le n - 3$ on every edge (`trans_adj_refined` in Lean 4), and $\kappa(G) \ge 2$ implies $x_{j+2} - x_j \le n - 3$ on sorted transmissions.
4. **Lemma 4 ($\operatorname{ecc}(v^*)$ Dichotomy).** For $n \ge 13$, $\Delta \ge 3$ (otherwise $C_n$ has diameter $\ge 6$). If $\operatorname{ecc}(v^*) = 3$ ($d_3 = |L_3(v^*)| \ge 1$, $l_2 = |L_2(v^*)|$), then $E(G^{[5]}) \subseteq (L_2 \times L_3) \cup \binom{L_3}{2}$ and every $w \in L_3$ has $\ge 1$ neighbor in $L_2$, giving $m_5 \le d_3(l_2 - 1) + \binom{d_3}{2}$. If $\operatorname{ecc}(v^*) \ge 4$, $l_2, l_3 \ge 2$.
5. **Lemma 5 ($L_2$ Excess Budget for $\operatorname{ecc}(v^*) = 3$).** For every $u \in L_2(v^*)$: if $\operatorname{ecc}(u) = 3$, $\operatorname{Tr}(u) \le 3n - 9 \le 4n - 16$ ($n \ge 7$); if $\operatorname{ecc}(u) \ge 4$, $|L_1(u)|, |L_2(u)|, |L_3(u)| \ge 2$ gives $\operatorname{Tr}(u) \le 4n - 16 + a_5(u) \le 4n - 16 + d_3$. Summing over $u \in L_2$ yields $\sum_{u \in L_2} (\operatorname{Tr}(u) - (4n - 16))_+ \le m_5$.
