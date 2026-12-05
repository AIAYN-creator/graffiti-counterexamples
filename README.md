# graffiti-counterexamples

[![DOI](https://zenodo.org/badge/github/1480783435.svg)](https://doi.org/10.5281/zenodo.24755026)
[![Lean Action CI](https://github.com/AIAYN-creator/graffiti-counterexamples/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/AIAYN-creator/graffiti-counterexamples/actions/workflows/lean_action_ci.yml)
[![Lean Spectral CI](https://github.com/AIAYN-creator/graffiti-counterexamples/actions/workflows/lean_spectral_ci.yml/badge.svg)](https://github.com/AIAYN-creator/graffiti-counterexamples/actions/workflows/lean_spectral_ci.yml)

Systematic counterexample hunting for open automated-conjecture inequalities (**TxGraffiti**, **AutoGraphiX**, **AutoGraphForge**, **Graffiti**) — pairing **local CPU search** (heuristics, SAT/SMT, VNS, simulated annealing) with **formal verification in Lean 4**.

## Key Highlights

- **End-to-End Spectral & Graph Formalizations in Lean 4 + Mathlib (`lean_spectral/`):** Formalized **Ky Fan's variational principle** (`KyFan.kyfan_sum_rayleigh_le`) with **8** machine-checked Brouwer distance-Laplacian (`D^L`) and distance-signless-Laplacian (`D^Q`) eigenvalue-sum refutations across $D \in \{3, 4, 5\}$, the general theorem **`regular ⇒ burning_number ≤ slater + 1`** (`BurningSlater.lean`), and **5** domination/burning refutations including rook graphs $K_{10} \square K_{10}$ and $K_{13} \square K_{13}$ (`GraphCalcDom.lean`) — zero `sorry`, zero `native_decide`.
- **Tightening Brouwer's $D^L$ & $D^Q$ Literature Thresholds:** Closed $D^Q$ ($D = 3$), $D^L$ ($D = 3, \delta \ge 2$), and **both $D^Q$ and $D^L$ ($D = 4, \kappa \ge 2$)** **100% for all $n \ge 3$** — lowering the literature thresholds from $n \ge 226$ ($D^Q$, Zhang–Wang–Miao 2026) and $n \ge 56$ ($D^L$, Huang `arXiv:2606.06945`) to every order $n$, via C++ exhaustive enumeration ($n \le 12$, >1.59B realizations), exact `Fraction` Karamata/DP + $2\times 2$ Rayleigh–Ritz MILP ($n \in \{13, 14\}$), CaDiCaL SAT ($n = 15$), and 2026 classical Brouwer theorems (`arXiv:2606.12197`, `arXiv:2609.31355`).
- **AutoGraphForge (`arXiv:2609.03478`) & TxGraffiti (`arXiv:2507.17780`) Audits:** Over **25** Lean 4 certified counterexamples across `lean/` and `lean_spectral/`, plus exact closed-form classification of **664** degenerate AGF conjectures up to $n = 20{,}000$ (`660` verified, `4` refuted).

## Results & Counterexamples

### Machine-Checked in Lean 4 (no `sorry`)

> **Verification scope note:** Every module in [`lean/`](lean/) compiles without Mathlib or `sorry` (`lake build`, fast CI). For the 6 spectral Brouwer certificates (`Brouwer_DQ_*`, `Brouwer_DL_*`), `lean/` verifies the graph properties, Wiener index, orthogonality, and exact integer Rayleigh-quotient lower bound; the sibling Mathlib package [`lean_spectral/`](lean_spectral/) formalizes **Ky Fan's variational principle** (`KyFan.kyfan_sum_rayleigh_le`) end-to-end and proves all **8** eigenvalue-sum refutations (`Brouwer_DQ_Tadpole33`, `Brouwer_DL_Barbell33`, `Brouwer_DL_D3N8`, `Brouwer_DQ_D4N7`, and both `D^L` and `D^Q` in `Brouwer_DL_D4N7` and `Brouwer_DL_D5N8`), plus `BurningSlater` (`burningNumber_le_slater_add_one`) and the 5 `GraphCalcDom` refutations, using only `[propext, Classical.choice, Quot.sound]`.

#### 1. Brouwer Spectral Conjectures (`D^L` & `D^Q`, End-to-End via `lean_spectral/`)

| Conjecture | Source | Statement | Counterexample | Lean 4 Certificate |
| --- | --- | --- | --- | --- |
| **`Brouwer-DQ`** | Alhevaz et al. (2021) / Zhang–Wang–Miao (*J. Comb. Optim.* Nov 2026) | `connected ∧ G ≠ P_n ⇒ ∑_{i=1}^k ρ_i^Q(G) ≤ W(G) + C(k+2,3)` | **$\mathrm{Tadpole}(3,3)$** ($n=6, k=3, W=31$, $\ge 42.48 > 41$) | [`Brouwer_DQ_Tadpole33.lean`](lean/GraffitiLean/Brouwer_DQ_Tadpole33.lean) / [`Spectral`](lean_spectral/LeanSpectral/Spectral/Brouwer_DQ_Tadpole33.lean) |
| **`Brouwer-DQ (D=4)`** | Alhevaz et al. (2021) / Zhang–Wang–Miao (*J. Comb. Optim.* Nov 2026) | `connected (D=4) ∧ G ≠ P_n ⇒ ∑_{i=1}^k ρ_i^Q(G) ≤ W(G) + C(k+2,3)` | **Spider $S_{2,2,2}$** ($n=7, m=6, D=4, k=4, W=48$, $\ge 69.7247 > 68$) | [`Brouwer_DQ_D4N7.lean`](lean/GraffitiLean/Brouwer_DQ_D4N7.lean) / [`Spectral`](lean_spectral/LeanSpectral/Spectral/Brouwer_DQ_D4N7.lean) |
| **`Brouwer-DL (D≤3, δ≥2, r≤3)`** | Zhou et al. (2025) / Huang (`arXiv:2606.06945`, Oct 2026) | `connected (D≤3, δ≥2, r≤3) ⇒ ∑_{i=1}^r ∂_i^L(G) ≤ W(G) + C(r+2,3)` | **$\mathrm{Barbell}(K_3, K_3)$** ($n=6, D=3, \delta=2, r=3, W=27$, $\ge 37.26 > 37$) | [`Brouwer_DL_Barbell33.lean`](lean/GraffitiLean/Brouwer_DL_Barbell33.lean) / [`Spectral`](lean_spectral/LeanSpectral/Spectral/Brouwer_DL_Barbell33.lean) |
| **`Brouwer-DL (D≤3)`** | Zhou et al. (2025) / Huang (`arXiv:2606.06945`, Oct 2026) | `connected (D≤3) ⇒ ∑_{i=1}^r ∂_i^L(G) ≤ W(G) + C(r+2,3)` | **$8$-vertex $\triangle + 5$ leaves** ($D=3, r=4, W=56$, $\ge 76.28 > 76$) | [`Brouwer_DL_D3N8.lean`](lean/GraffitiLean/Brouwer_DL_D3N8.lean) / [`Spectral`](lean_spectral/LeanSpectral/Spectral/Brouwer_DL_D3N8.lean) |
| **`Brouwer-DL / DQ (D=4, δ≥2)`** | Zhou et al. (2025) / Alhevaz et al. (2021) | `connected (D=4, δ≥2) ⇒ ∑_{i=1}^r λ_i(D^L / D^Q) ≤ W(G) + C(r+2,3)` | **$K_3 - v - K_3$** ($n=7, m=8, D=4, \delta=2, r=4, W=46$, $D^L \ge 68.8148$, $D^Q \ge 66.3684 > 66$) | [`Brouwer_DL_D4N7.lean`](lean/GraffitiLean/Brouwer_DL_D4N7.lean) / [`Spectral`](lean_spectral/LeanSpectral/Spectral/Brouwer_DL_D4N7.lean) |
| **`Brouwer-DL / DQ (D=5, δ≥2)`** | Zhou et al. (2025) / Alhevaz et al. (2021) | `connected (D=5, δ≥2) ⇒ ∑_{i=1}^r λ_i(D^L / D^Q) ≤ W(G) + C(r+2,3)` | **$K_3 - u - v - K_3$** ($n=8, m=9, D=5, \delta=2, r=5, W=72$, $D^L \ge 113.0471$, $D^Q \ge 110.3647 > 107$) | [`Brouwer_DL_D5N8.lean`](lean/GraffitiLean/Brouwer_DL_D5N8.lean) / [`Spectral`](lean_spectral/LeanSpectral/Spectral/Brouwer_DL_D5N8.lean) |

#### 2. AutoGraphForge (`arXiv:2609.03478`, `status: "proposed"`)

| Conjecture ID(s) | Statement | Counterexample | Lean 4 Certificate |
| --- | --- | --- | --- |
| **`f10e68d1`** | `(nontrivial ∧ K_4_free ∧ regular) ⇒ μ*(G) ≤ 4·radius(G) - 1` | **$K_{8,8}$** ($n=16, m=64$, $\mu^* = 8 > 7$) | [`AGF_K88.lean`](lean/GraffitiLean/AGF_K88.lean) |
| **`97c6a202` / `c9330a46`** | `(nontrivial ∧ K_4_free)` & `(connected ∧ regular) ⇒ μ*(G) ≤ 2·diameter(G) + 7` | **$K_{12,12}$** ($n=24, m=144$, $\mu^* = 12 > 11$) | [`AGF_K12_12.lean`](lean/GraffitiLean/AGF_K12_12.lean) |
| **`1bc05f9a`** | `(nontrivial ∧ bipartite) ⇒ μ*(G) ≤ (3/4)·i(G) + 11/2` | **$\mathrm{Cr}(10)$** ($n=20, m=90$, $i=2, \mu^* = 9 > 7$) | [`AGF_Crown10.lean`](lean/GraffitiLean/AGF_Crown10.lean) |
| **`f720e34c`** | `(nontrivial ∧ connected ∧ subcubic) ⇒ θ(G) ≤ 10` | **$P_{26}$** ($n=26, m=25$, $\theta(P_{26}) \ge 13 > 10$) | [`AGF_P26.lean`](lean/GraffitiLean/AGF_P26.lean) |
| **`3d7c8845`** | `(nontrivial ∧ claw_free ∧ subcubic) ⇒ θ(G) ≤ (4/3)·R(G) + 1` | **$P_{37}$** ($n=37, R=13, \theta \ge 19 > 18.33$) | [`AGF_P37.lean`](lean/GraffitiLean/AGF_P37.lean) |
| **`a2ea93c1` / `5becbe6b` / `79f1b599`** | `radius ≤ (3/2)·s`, `radius ≤ 3s - 2`, `diam ≤ (14/5)·s + 7/5` | **$\mathrm{SlaterPouch}(10,4)$** ($n=14, s\le 2, \mathrm{rad}\ge 5, \mathrm{diam}\ge 9$) | [`AGF_SlaterPouch14.lean`](lean/GraffitiLean/AGF_SlaterPouch14.lean) |
| **`2514da14`** | `(nontrivial ∧ connected ∧ planar) ⇒ Z(G) ≤ (4/5)·a(G) + 2` | **Triangular Book $B_{12}$** ($n=14, m=25, a=12, Z\ge 12 > 11.6$) | [`AGF_Book12.lean`](lean/GraffitiLean/AGF_Book12.lean) |
| **`c1f47a58`** | `(nontrivial ∧ claw_free) ⇒ γ̃_c(G) ≤ (3/2)·radius(G) + 3` | **Clique Corona $K_8 \odot K_1$** ($n=16, m=36, \mathrm{rad}\le 2, \tilde{\gamma}_c \ge 8 > 6$) | [`AGF_CliqueCorona8.lean`](lean/GraffitiLean/AGF_CliqueCorona8.lean) |
| **`c5b6f0ad`** | `(nontrivial ∧ eulerian ∧ triangle_free) ⇒ θ(G) ≤ 2·γ(G) + 6` | **Subdivision $S(K_7)$** ($n=28, m=42, \gamma \le 7, \theta \ge 21 > 20$) | [`AGF_SubdivK7.lean`](lean/GraffitiLean/AGF_SubdivK7.lean) |
| **`08b5d6b0`** | `(nontrivial ∧ claw_free) ⇒ θ(G) ≤ 3·radius(G)` | **Line Graph $L(K_9)$** ($n=36, m=252, \mathrm{rad} \le 2, \theta \ge 7 > 6$) | [`AGF_LineK9.lean`](lean/GraffitiLean/AGF_LineK9.lean) |
| **`f81bcfc1` / `e94b4e99` / `63d03805` / `c4fb0a62` / `3c780930`** | `triangle_free ⇒ χ ≤ 3`, `χ ≤ (3/2)ω`, `χ ≤ 2ω-1`, `K_4_free ⇒ χ ≤ ω+1`, `triangle_free ⇒ χ ≤ burning` | **Grötzsch Graph $M_4$** ($n=11, \omega=2, \mathrm{burn}\le 3, \chi \ge 4$) | [`AGF_Grotzsch.lean`](lean/GraffitiLean/AGF_Grotzsch.lean) |
| **`fe71fb58` / `de34b0ca`** | `(nontrivial ∧ connected) ⇒ burning ≤ slater + 1` & `burning - 1 ≤ slater` | **$\mathrm{Lollipop}(9, 10)$** ($n=19, s\le 2, \mathrm{burn} \ge 4 > 3$) | [`AGF_Lollipop19.lean`](lean/GraffitiLean/AGF_Lollipop19.lean) |
| **`6f50a7e4`** | `nontrivial ⇒ vertex_cover ≤ (35/18)·H(G)` | **$K_{37}$** ($n=37, m=666, H=37/2, \tau \ge 36 > 1295/36$) | [`AGF_K37.lean`](lean/GraffitiLean/AGF_K37.lean) |
| **`e1edb4ba` / `3ec844a4`** | `cograph ∧ tree ⇒ θ ≤ (11/12)Z_c + 13/12` & `cograph ⇒ θ ≤ (7/9)Z_c + 26/9` | **Star $K_{1,14}$** ($n=15, Z_c \le 14, \theta \ge 14$) | [`AGF_Star14.lean`](lean/GraffitiLean/AGF_Star14.lean) |
| **`c6657d7f`** | `(K_4_free ∧ claw_free) ⇒ diam ≤ (43/15)·s + 4/15` | **$P_{30}$** ($n=30, s \le 10, \mathrm{diam} \ge 29 > 434/15$) | [`AGF_P30.lean`](lean/GraffitiLean/AGF_P30.lean) |
| **`ef014669` / `4f669df0` / `20bf7ad6` / `3852e887` / `7c300bcc`** | `Z ≤ (5/4)F_2+15/4`, `Z ≤ (3/2)δ+7/2`, `Z ≤ (4/3)F_2+14/3`, `Z ≤ (2/3)nullity+6`, `Z ≤ F_2+6` | **Combs $C_{12}, C_{14}, C_{16}$** ($F_2=1, \delta=1, \mathrm{null}=0, Z \ge k/2$) | [`AGF_Combs.lean`](lean/GraffitiLean/AGF_Combs.lean) |
| **`2da0fe6a`** | `nontrivial ⇒ γ_dR ≤ (21/8)·triameter + 3` | **Rook Graph $K_{10} \square K_{10}$** ($n=100, \mathrm{tri}=6, \gamma_{dR}=20 > 18.75$) | [`GraphCalcDom.lean`](lean_spectral/LeanSpectral/GraphCalcDom.lean) |
| **`227806e7`** | `nontrivial ⇒ γ_dR ≤ (13/4)·residue + 5/2` | **Rook Graph $K_{13} \square K_{13}$** ($n=169, \mathrm{res}=7, \gamma_{dR}=26 > 25.25$) | [`GraphCalcDom.lean`](lean_spectral/LeanSpectral/GraphCalcDom.lean) |
| **`b2dcf079` / `4df337b2`** | `(claw_free ∧ tree) ⇒ γ_oc ≤ (11/8)γ_R - 3/4` & `γ_oc ≤ (11/12)γ_dR - 3/4` | **$P_{18}$** ($\gamma_{oc}=16 > 15.75$, $\gamma_R \le 12, \gamma_{dR} \le 18$) | [`GraphCalcDom.lean`](lean_spectral/LeanSpectral/GraphCalcDom.lean) |
| **`45c400af`** | `(eulerian ∧ subcubic) ⇒ (1/3)γ_r + 4/3 ≤ burning` | **$C_{59}$** ($\gamma_r=21, \mathrm{burn} \le 8 < 25/3$) | [`GraphCalcDom.lean`](lean_spectral/LeanSpectral/GraphCalcDom.lean) |
| **`362e6355`** | `(claw_free ∧ triangle_free) ⇒ γ_oc ≤ (7/4)γ_t` | **$P_{20}$** ($\gamma_{oc}=18 > 17.5, \gamma_t \le 10$) | [`NarrowRefutations.lean`](lean_spectral/LeanSpectral/NarrowRefutations.lean) |
| **`fa7f6f9d`** | `(bipartite ∧ cograph) ⇒ Z_+ ≤ γ_r3` | **$K_{7,7}$** ($Z_+ = 7 > 6, \gamma_{r3} \le 6$) | [`NarrowRefutations.lean`](lean_spectral/LeanSpectral/NarrowRefutations.lean) |
| **`2ebcc03f`** | `(bipartite ∧ cograph) ⇒ Z ≤ (2/3)Z_2 + 16/3` | **$K_{1,16}$** ($Z = 15 > 44/3, Z_2 \le 14$) | [`NarrowRefutations.lean`](lean_spectral/LeanSpectral/NarrowRefutations.lean) |
| **`079a9fcc` / `8e703e05` / `9d723793` / `6b0b46e9` / `5df4c760`** | Reverse implications (`ineq ⇒ ¬tree / ¬connected / ¬eulerian`; 5 Lean certs out of 95 verified refutations) | **$P_{88}, P_{52}, K_{17}, K_{1,15}, K_{2,12}$** (e.g. `4δ < Z_2 ⇒ ¬eulerian` refuted by $K_{2,12}$) | [`RevRefutations.lean`](lean_spectral/LeanSpectral/RevRefutations.lean) |

#### 3. TxGraffiti (`arXiv:2507.17780`)

| Conjecture | Source | Statement | Counterexample | Lean 4 Certificate |
| --- | --- | --- | --- | --- |
| **`TXG-2023`** | TxGraffiti (`arXiv:2507.17780`; baseline, also refuted in 2026 by Bıyıkoğlu / `arXiv:2606.15761`) | `connected ⇒ μ*(G) ≤ H(G)` | **$F_4$** ($n=9, m=12$, $\mu^* = 4 > 3.6$) | [`TXG2023_F4.lean`](lean/GraffitiLean/TXG2023_F4.lean) |

### Analytic & SAT Closures

- **Brouwer $D^Q$ ($D = 3$) & $D^L$ ($D = 3, \delta \ge 2$):** Unconditionally closed for all $n$ via exhaustive `graph8c`/`graph9c` sweeps, `n = 10` SAT proof (`e(G^[3]) >= 21` UNSAT), and 2026 classical Brouwer theorems (`arXiv:2606.12197`, `arXiv:2609.31355`) ([`brouwer-distance-laplacian-d3-closure.md`](conjectures/brouwer-distance-laplacian-d3-closure.md)).
- **Brouwer $D^Q$ ($D = 4, \kappa \ge 2$):** **100% closed for all $n \ge 3$** (lowering the $n \ge 226$ threshold of Zhang–Wang–Miao 2026) via exhaustive C++ enumeration ($n \le 12$), $2 \times 2$ Rayleigh–Ritz + 3-block Cauchy–Schwarz + Turán/Lipschitz MILP ($n \in [13, 15]$), and classical Brouwer ($n \ge 16$) ([`brouwer-distance-laplacian-d4-closure.md`](conjectures/brouwer-distance-laplacian-d4-closure.md)).
- **Brouwer $D^L$ ($D = 4, \kappa \ge 2$):** **100% closed for all $n \ge 3$** (lowering the $n \ge 56$ threshold of Huang, `arXiv:2606.06945`, to all $n$) via exhaustive C++ enumeration ($n \le 12$), Víctor's Theorem E (balls + siblings + edge-Lipschitz $|\operatorname{Tr}(u) - \operatorname{Tr}(w)| \le n - 3$, closing $n \in \{13, 14\}$ in exact `Fraction` arithmetic), CaDiCaL SAT ($n = 15$), and classical Brouwer ($n \ge 16$) ([`brouwer-distance-laplacian-d4-closure.md`](conjectures/brouwer-distance-laplacian-d4-closure.md)).
- **Ramane–Kitturmath (2023) & Regular Ghanbari Sombor Conjecture (2022):** Unconditionally proved for all regular graphs via Galois theory ([`ramane-kitturmath-sombor-regular-closure.md`](conjectures/ramane-kitturmath-sombor-regular-closure.md)).
- **Regular `burning ≤ slater + 1`:** Formally proved in Lean 4 for all finite $r$-regular graphs via maximal 2-packings ([`BurningSlater.lean`](lean_spectral/LeanSpectral/BurningSlater.lean)).
- **Degenerate AutoGraphForge Conjectures (`664` conjectures):** Exact closed-form evaluation (`Fraction` arithmetic up to $n = 20{,}000$) over `cograph ∧ tree`, `claw_free ∧ tree`, `eulerian ∧ subcubic`, and `cograph ∧ cubic` ([`search/agf_degen/`](search/agf_degen/)): `660` hold throughout, `4` refuted (`e1edb4ba`, `b2dcf079`, `4df337b2`, `45c400af`).

## Verification Boundary

Each result in this repository is closed in one of two ways: **machine-checked in Lean 4** or **computationally closed** by external solvers / exhaustive enumeration. A closure is called "Lean" only when every step down to the conclusion is a Lean theorem.

### Machine-checked (Lean 4)

All modules in `lean/` and `lean_spectral/` compile with `lake build` with zero `sorry`, `admit`, or `native_decide`; `#print axioms` in [`LeanSpectral.lean`](lean_spectral/LeanSpectral.lean) reports only `[propext, Classical.choice, Quot.sound]`.

| Module | What is proved |
| --- | --- |
| [`lean/`](lean/) (Mathlib-free) | Graph data, Wiener indices, orthogonality, exact integer Rayleigh quotients, and combinatorial AGF/TxGraffiti certificates. |
| [`KyFan.lean`](lean_spectral/LeanSpectral/KyFan.lean) | Ky Fan's variational principle (`kyfan_sum_rayleigh_le`, `rayleigh_le_eigenvalues₀_zero`). |
| [`lean_spectral/LeanSpectral/Spectral/`](lean_spectral/LeanSpectral/Spectral/) | The 8 Brouwer $D^L$ / $D^Q$ eigenvalue-sum refutations across $D \in \{3, 4, 5\}$. |
| [`BurningSlater.lean`](lean_spectral/LeanSpectral/BurningSlater.lean), [`GraphCalcDom.lean`](lean_spectral/LeanSpectral/GraphCalcDom.lean) | `burning ≤ slater + 1` for regular graphs, and the 5 GraphCalc domination/burning refutations. |
| [`NarrowRefutations.lean`](lean_spectral/LeanSpectral/NarrowRefutations.lean), [`RevRefutations.lean`](lean_spectral/LeanSpectral/RevRefutations.lean), [`SmallTreeRefutations.lean`](lean_spectral/LeanSpectral/SmallTreeRefutations.lean), [`SmallCubicRefutations.lean`](lean_spectral/LeanSpectral/SmallCubicRefutations.lean) | Representative AutoGraphForge refutations (narrow, reverse, small-tree `T₁₀, T₁₆, T₁₇`, and cubic `Q₁₄, L₁₆`), each with its witness graph and exact invariant values. |
| [`BrouwerSpectralBounds.lean`](lean_spectral/LeanSpectral/BrouwerSpectralBounds.lean) | General spectral inequalities behind the Brouwer closures: 2- and 3-block Cauchy–Schwarz (`two_block`, `three_block`, and `_explicit` forms) and the $2\times 2$ Rayleigh–Ritz bound on $\operatorname{span}(\mathbf{1}, x)$ (`rayleigh_ritz_rowsum_eigenvalue`). |
| [`BrouwerGraphBounds.lean`](lean_spectral/LeanSpectral/BrouwerGraphBounds.lean) | General distance inequalities: $d^2 \le Dd - (D-1) + (D-1)[d=D]$ and its sum over pairs (`sum_dist_sq_le_diam`); disjoint radius-$\lfloor (D-1)/2 \rfloor$ balls (`card_ball_ge` proving $|B_k(v)| \ge 2k+1$ under `IsTwoConnected`) and Turán edge bound (`distGraph_card_edgeFinset_le`); `Tr(v) ≥ 2n - 2 - Δ`, `Tr(v) ≤ 5n - 25` (`trans_le_D5`), refined edge-Lipschitz `Tr(u) - Tr(v) ≤ n - 3` (`trans_adj_refined`), and 2-connected ramp `x_{j+2} - x_j ≤ n - 2`. |
| [`BrouwerD5Asymptotic.lean`](lean_spectral/LeanSpectral/BrouwerD5Asymptotic.lean) | Unconditional polynomial inequalities `P5L_nonpos` ($n \ge 21$) and `P5Q_le` ($n \ge 22$), Wiener layer identity `wiener2_eq`, `2W ≤ n(5n - 25)`, and conditional asymptotic closures `brouwer_DL_D5` / `brouwer_DQ_D5`. |

**Stated as hypotheses in Lean, not proved there:**
- $(x - \bar{t}\mathbf{1})^T D^Q (x - \bar{t}\mathbf{1}) \ge c\cdot V$ (e.g. $c = n - 2$) in `rayleigh_ritz_rowsum_eigenvalue`.
- `hKF` (Ky Fan subadditivity on the layer matrix decomposition) and `hBr` (classical Brouwer bounds from `arXiv:2606.12197` / `arXiv:2609.31355`) in `brouwer_DL_D5` / `brouwer_DQ_D5`.
- Restricting Turán from all of $V$ to $V_D$ ($\operatorname{ex}(|V_D|, K_{\lfloor n/D \rfloor + 1})$).

### Computationally closed (C++ / HiGHS MILP / CaDiCaL SAT)

These closures rely on solver output or exhaustive enumeration and are **not** Lean-checked:
- **Brouwer $D^Q / D^L$, $D = 3$:** Exhaustive `graph8c`/`graph9c` sweeps and $n = 10$ SAT (`e(G^[3]) ≥ 21` UNSAT, CaDiCaL).
- **Brouwer $D^Q$, $D = 4, \kappa \ge 2$:** Exhaustive C++ enumeration ($n \le 12$) + HiGHS MILP over the Lean-checked bounds ($n \in [13, 15]$) + classical Brouwer ($n \ge 16$).
- **Brouwer $D^L$, $D = 4, \kappa \ge 2$:** **100% closed for all $n \ge 3$**: exhaustive C++ ($n \le 12$), Theorem E exact `Fraction` Karamata/DP ($n \in \{13, 14\}$), CaDiCaL SAT ($n = 15$), and classical Brouwer ($n \ge 16$).
- **Brouwer $D^L$, $D = 5$:** Exhaustive C++ ($n \le 12$), Theorem E exact `Fraction` Karamata/DP ($n \in \{18, 19, 20\}$ + partial `13..17`), and Ky Fan + Brouwer ($n \ge 21$); `13` pairs open in $n \in [13, 17]$.
- **Brouwer $D^Q$, $D = 5, \kappa \ge 2$:** Exhaustive C++ ($n \le 12$, `359.8M` realizations), analytic $2\times 2$ Rayleigh–Ritz + $\operatorname{ecc}(v^*)$ dichotomy ($n \in [13, 21]$, with `(14,7)`, `(13,6)`, `(13,7)` certified `< 0` via exact one-hot MILP), and Ky Fan + Brouwer (`P5Q_le` in Lean 4, $n \ge 22$).
- **AutoGraphForge sweeps (`search/agf_degen/`):** Exact `Fraction` arithmetic up to $n = 20{,}000$, and exhaustive small-graph sweeps across all trees $n \le 18$ (`123,867` trees at $n = 18$) and all connected cubic graphs $n \le 16$ (`4,060` graphs at $n = 16$, matched against OEIS A005967 & A002851), yielding `138` brute-force verified refutations in [`candidates/agf_small_refuted.json`](candidates/agf_small_refuted.json) (`81` `⇒ ¬cubic`, `57` `⇒ ¬tree`; `7` Lean-certified).

## Active Open Research Lines

1. **TXG-2020 ($r \ge 4$):** $i(G) \le \mu^*(G)$ for connected $r$-regular graphs ($r=3$ refuted in 2026; **$r \ge 4$ open**). Attacking $r=4$ via `(4,B3)-CNF` + exact $U$-blocking lemma SAT/CEGAR ([`search/txg2020_r4_cegar.py`](search/txg2020_r4_cegar.py)).
2. **AutoGraphForge Survivors (`arXiv:2609.03478`):** Parametric & SA/VNS sweeps across the remaining `status: "proposed"` spectral, distance, and domination conjectures ([`search/agf_sweep_proposed.py`](search/agf_sweep_proposed.py)).
3. **Graffiti / AutoGraphiX:** Randić vs. radius / average distance and surviving `A.568` ($\gamma \cdot \rho$).

## Philosophy

1. **Compute first, prove second:** Burning LLM tokens to guess random graphs is slow and expensive. We use Python/C++/SAT/ILP on local CPU to search millions of graphs and surface tight near-misses or counterexamples.
2. **Formal certification:** Every candidate counterexample is translated into **Lean 4** so that both the graph properties (connectivity, regularity, invariants) and the inequality violation are machine-checked without `sorry`.
3. **Human + AI collaboration:** Human mathematical intuition (parametric graph families, structural obstructions, chemical/spectral graph theory) guides the search space; agents write, run, and verify the search and Lean proofs.

## Repository Structure

```text
graffiti-counterexamples/
├── conjectures/     # Tracked open conjectures (statement, status, literature links)
├── search/          # CPU search scripts (VNS, simulated annealing, SAT/SMT, NetworkX)
├── candidates/      # Near-misses & candidate counterexamples (graph6 / edge lists)
├── graveyard/       # False positives, caught bugs, and already-resolved 2026 problems
├── lean/            # Mathlib-free Lean 4 certificates (fast CI)
├── lean_spectral/   # Mathlib-backed Ky Fan formalization + end-to-end Brouwer proofs
├── lean_cert/       # Lean 4 encoder/verifier for TXG-2020 (TxgCert.Encoding)
├── INVARIANTS.md    # Exact mathematical definitions of all tracked graph invariants
├── CONTRIBUTING.md  # Guide for human mathematicians and AI agents
└── LICENSE          # MIT License
```

## Requirements

- **Lean 4** (pinned via `lean-toolchain` in `lean/` and `lean_spectral/`, managed with `elan` + `lake`)
- **Python 3.12+** (pinned in [`requirements.txt`](requirements.txt))

## Reproducing Results

```bash
# 1. Verify all Mathlib-free Lean 4 certificates (~30s)
cd lean && lake build

# 2. Verify Ky Fan + all 8 Brouwer spectral eigenvalue refutations (Mathlib)
cd lean_spectral && lake exe cache get && lake build

# 3. Reproduce the n=10, D=3, delta>=2 SAT closure (UNSAT across all 3 partition cases)
pip install -r requirements.txt
python search/brouwer_n10_d3_sat.py
```

See [CONTRIBUTING.md](CONTRIBUTING.md) for the workflow to propose a conjecture, run a search, or submit a formally verified counterexample.

## Citation

If you use these counterexamples, search scripts, or Lean 4 formalizations, please cite:

```bibtex
@software{llorens_gimenez_2026_graffiti_counterexamples,
  author       = {Llorens Gim{\'e}nez, Mart{\'i}n},
  title        = {graffiti-counterexamples: CPU Search and Lean 4 Certificates for Graph Theory Conjectures},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24755026},
  url          = {https://github.com/AIAYN-creator/graffiti-counterexamples}
}
```
