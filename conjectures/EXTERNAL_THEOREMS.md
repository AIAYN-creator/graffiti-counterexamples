# External Theorems & Gap Impact

This document tracks every external theorem or unproven Lean hypothesis used by the closures in `conjectures/`, its exact hypotheses, where it is applied, and how any formalization gaps affect (or do not affect) the computational closures.

## 1. External Theorems Used

| Reference | Statement Used | Exact Hypotheses | Where Applied |
| --- | --- | --- | --- |
| **Classical Brouwer for $L(H)$ & $Q(H)$** (`arXiv:2606.12197`, `arXiv:2609.31355`, 2026) | For any simple graph $H$ on $n$ vertices and $1 \le r \le n - 1$, $\sum_{i=1}^r \lambda_i(M(H)) \le \|E(H)\| + \binom{r+1}{2}$ for $M \in \{L, Q\}$. | Simple undirected graph $H$ (applied to each layer $H_j = G^{[\ge j]}$ for $2 \le j \le D$). | $D = 3$ large-$n$ tail; $D = 4$ ($n \ge 16$); $D = 5$ ($n \ge 21$ for $D^L$, $n \ge 22$ for $D^Q$). Formalized conditionally as `hBr` in [`BrouwerD5Asymptotic.lean`](../lean_spectral/LeanSpectral/BrouwerD5Asymptotic.lean). |
| **Huang (2026)** (`arXiv:2606.06945`) / **Zhou et al. (2025)** | Baseline Brouwer $D^L$ bounds and $D = 4, \kappa \ge 2$ threshold ($n \ge 56$). | Connected / $2$-connected graphs of bounded diameter. | Literature baseline tightened to all $n \ge 3$ in [`brouwer-distance-laplacian-d4-closure.md`](brouwer-distance-laplacian-d4-closure.md). |
| **Zhang–Wang–Miao (2026)** / **Alhevaz et al. (2021)** | Baseline Brouwer $D^Q$ bounds and $D = 4, \kappa \ge 2$ threshold ($n \ge 226$). | Connected / $2$-connected graphs of bounded diameter. | Literature baseline tightened to all $n \ge 3$ in [`brouwer-distance-laplacian-d4-closure.md`](brouwer-distance-laplacian-d4-closure.md). |

> **Note on "Theorem E" (original project result, not external literature):** "Theorem E" referenced in the $D = 4$ and $D = 5$ $D^L$ closures is an **original analytical bound developed for this project** (contributed by Víctor and independently verified with exact `Fraction` arithmetic via `summary.py` / `lemmacheck.py`). It combines ball-inclusion layer bounds ($b_k(u) \ge |B_{k-i}(c)| + 2(2i - k - 1)$), parent–sibling coupling in $L_1(c)$–$L_2(c)$, edge-Lipschitz ($|\operatorname{Tr}(u) - \operatorname{Tr}(w)| \le n - 3$), and exact Karamata / max-plus DP optimization over integer transmission vectors.

## 2. Impact of Declared Lean Gaps

1. **Ball-size lower bound $|B_r(u)| \ge 2r + 1$ for $\kappa \ge 2$:**
   - **Status:** Now **proved in Lean 4** (`card_ball_ge` in [`BrouwerGraphBounds.lean`](../lean_spectral/LeanSpectral/BrouwerGraphBounds.lean)) for all $2$-connected graphs and $k < \operatorname{ecc}(v)$, yielding $|B_2(u)| \ge 5$ for $D = 5$ unconditionally. (For $D = 4$, $|B_1(u)| \ge 3$ only; the cycle $C_8$ shows $|B_1(u)| \ge 4$ is false, and no published closure uses $\lfloor n/4 \rfloor$ from balls.)
2. **Rayleigh–Ritz $2\times 2$ lower bound $(x - \bar{t}\mathbf{1})^T D^Q (x - \bar{t}\mathbf{1}) \ge (n - 2)V$:**
   - **Status:** Stated as hypothesis `hc` (`c = n - 2`) in [`BrouwerSpectralBounds.lean`](../lean_spectral/LeanSpectral/BrouwerSpectralBounds.lean) (`rayleigh_ritz_rowsum_eigenvalue`).
   - **Impact:** Used in the $D = 4$ ($n \in [13, 15]$) and $D = 5$ ($n \ge 13$) $D^Q$ MILP / analytic bounds. Does **not** affect the exhaustive C++ closures ($n \le 12$), which check exact graph realizations directly.
3. **Turán restriction to $V_D$ ($\operatorname{ex}(|V_D|, K_{\lfloor n/D \rfloor + 1})$ vs $\operatorname{ex}(n, K_{\lfloor n/D \rfloor + 1})$):**
   - **Status:** [`BrouwerGraphBounds.lean`](../lean_spectral/LeanSpectral/BrouwerGraphBounds.lean) formalizes `distGraph_card_edgeFinset_le` over all $n$ vertices (`turanNumber n ⌊n/m⌋`); restricting to the active vertices $V_D$ (size $k_D$) is used in the $D = 5$ MILP/analytic bounds (`m_5 <= ex(k_5, K_{floor(n/5)+1})`).
4. **Ky Fan decomposition step (`hKF` in `BrouwerD5Asymptotic.lean`):**
   - **Status:** Assumed as `hKF`; the polynomial inequalities (`P5L_nonpos`, `P5Q_le`) and Wiener layer identity (`wiener2_eq`) are Lean-proved without `sorry`.
