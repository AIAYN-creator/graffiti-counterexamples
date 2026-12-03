# AutoGraphForge (`arXiv:2609.03478`, Sept 2026) — Refuted `status == "proposed"` Conjectures

Swept 386 unique `status == "proposed"` conjectures from `AutoGraphForge/results/cegis_results.json` (out of 6,522 total entries) against our parametric gallery (`search/agf_sweep_proposed.py`).

## Clean Refutations (not present in `cegis_refuted.json` or `audit_top.json`)

1. **`f10e68d1`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_K88.lean`](../lean/GraffitiLean/AGF_K88.lean))
   - **Statement:** `(((nontrivial) ∧ (K_4_free)) ∧ (regular)) ⇒ min_maximal_matching_number ≤ ((4 · radius) + -1)`
   - **Counterexample:** $K_{8,8}$ ($n = 16, m = 64$, $8$-regular, triangle-free / $K_4$-free, $\mathrm{radius} = 2$)
   - **Violation:** $\mu^*(K_{8,8}) = 8 > 4(2) - 1 = 7$

2. **`97c6a202`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_K12_12.lean`](../lean/GraffitiLean/AGF_K12_12.lean))
   - **Statement:** `((nontrivial) ∧ (K_4_free)) ⇒ min_maximal_matching_number ≤ ((2 · diameter) + 7)`
   - **Counterexample:** $K_{12,12}$ ($n = 24, m = 144$, triangle-free / $K_4$-free, $\mathrm{diameter} = 2$)
   - **Violation:** $\mu^*(K_{12,12}) = 12 > 2(2) + 7 = 11$

3. **`c9330a46`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_K12_12.lean`](../lean/GraffitiLean/AGF_K12_12.lean))
   - **Statement:** `(((nontrivial) ∧ (connected)) ∧ (regular)) ⇒ min_maximal_matching_number ≤ ((2 · diameter) + 7)`
   - **Counterexample:** $K_{12,12}$ ($n = 24, m = 144$, connected, $12$-regular, $\mathrm{diameter} = 2$)
   - **Violation:** $\mu^*(K_{12,12}) = 12 > 2(2) + 7 = 11$

4. **`1bc05f9a`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_Crown10.lean`](../lean/GraffitiLean/AGF_Crown10.lean))
   - **Statement:** `((nontrivial) ∧ (bipartite)) ⇒ min_maximal_matching_number ≤ (((3/4) · independent_domination_number) + (11/2))`
   - **Counterexample:** Crown graph $\mathrm{Cr}(10) = K_{10,10} - M$ ($n = 20, m = 90$, bipartite, $9$-regular)
   - **Violation:** $i(\mathrm{Cr}(10)) = 2$, while $\mu^*(\mathrm{Cr}(10)) = 9 > \frac{3}{4}(2) + \frac{11}{2} = 7.0$

5. **`f720e34c`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_P26.lean`](../lean/GraffitiLean/AGF_P26.lean))
   - **Statement:** `(((nontrivial) ∧ (connected)) ∧ (subcubic)) ⇒ vertex_clique_cover_number ≤ 10`
   - **Counterexample:** Path $P_{26}$ ($n = 26, m = 25$, triangle-free)
   - **Violation:** $\theta(P_{26}) \ge 13 > 10$

6. **`3d7c8845`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_P37.lean`](../lean/GraffitiLean/AGF_P37.lean))
   - **Statement:** `(((nontrivial) ∧ (claw_free)) ∧ (subcubic)) ⇒ vertex_clique_cover_number ≤ (((4/3) · residue) + 1)`
   - **Counterexample:** Path $P_{37}$ ($n = 37, m = 36$, $R(P_{37}) = 13$)
   - **Violation:** $\theta(P_{37}) \ge 19 > \frac{4}{3}(13) + 1 = 18.\overline{3}$

7. **`a2ea93c1` / `5becbe6b` / `79f1b599`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_SlaterPouch14.lean`](../lean/GraffitiLean/AGF_SlaterPouch14.lean))
   - **Statements:** `radius ≤ (3/2)·slater`, `radius ≤ 3·slater - 2`, `diameter ≤ (14/5)·slater + 7/5` (on chordal / $K_4$-free / planar)
   - **Counterexample:** $\mathrm{SlaterPouch}(10, 4)$ ($n = 14$, $s \le 2$, $\mathrm{rad} \ge 5$, $\mathrm{diam} \ge 9$)

8. **`2514da14`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_Book12.lean`](../lean/GraffitiLean/AGF_Book12.lean))
   - **Statement:** `(((nontrivial) ∧ (connected)) ∧ (planar)) ⇒ zero_forcing_number ≤ (((4/5) · annihilation_number) + 2)`
   - **Counterexample:** Triangular Book $B_{12}$ ($n = 14, m = 25$, $a(B_{12}) = 12$)
   - **Violation:** $Z(B_{12}) \ge 12 > \frac{4}{5}(12) + 2 = 11.6$

9. **`c1f47a58`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_CliqueCorona8.lean`](../lean/GraffitiLean/AGF_CliqueCorona8.lean))
   - **Statement:** `((nontrivial) ∧ (claw_free)) ⇒ outer_connected_domination_number ≤ (((3/2) · radius) + 3)`
   - **Counterexample:** Clique Corona $K_8 \odot K_1$ ($n = 16, m = 36$, $\mathrm{rad} \le 2$)
   - **Violation:** $\tilde{\gamma}_c(K_8 \odot K_1) \ge 8 > \frac{3}{2}(2) + 3 = 6$

10. **`c5b6f0ad`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_SubdivK7.lean`](../lean/GraffitiLean/AGF_SubdivK7.lean))
    - **Statement:** `(((nontrivial) ∧ (eulerian)) ∧ (triangle_free)) ⇒ vertex_clique_cover_number ≤ ((2 · domination_number) + 6)`
    - **Counterexample:** Subdivision $S(K_7)$ ($n = 28, m = 42$, $\gamma \le 7$)
    - **Violation:** $\theta(S(K_7)) \ge 21 > 2(7) + 6 = 20$

11. **`08b5d6b0`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_LineK9.lean`](../lean/GraffitiLean/AGF_LineK9.lean))
    - **Statement:** `((nontrivial) ∧ (claw_free)) ⇒ vertex_clique_cover_number ≤ (3 · radius)`
    - **Counterexample:** Line graph $L(K_9)$ ($n = 36, m = 252$, $\mathrm{rad} \le 2$)
    - **Violation:** $\theta(L(K_9)) \ge 7 > 3(2) = 6$

12. **`f81bcfc1` / `e94b4e99` / `63d03805` / `c4fb0a62` / `3c780930`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_Grotzsch.lean`](../lean/GraffitiLean/AGF_Grotzsch.lean))
    - **Statements:** `triangle_free ⇒ χ ≤ 3`, `χ ≤ (3/2)ω`, `triangle_free ⇒ χ ≤ 2ω - 1`, `K_4_free ⇒ χ ≤ ω + 1`, `triangle_free ⇒ χ ≤ burning_number`
    - **Counterexample:** Grötzsch graph $M_4$ ($n = 11$, triangle-free, $\omega = 2$, $\mathrm{burn} \le 3$, $\chi \ge 4$)

13. **`fe71fb58` / `de34b0ca`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_Lollipop19.lean`](../lean/GraffitiLean/AGF_Lollipop19.lean))
    - **Statements:** `((nontrivial) ∧ (connected)) ⇒ burning_number ≤ slater + 1` and `burning_number - 1 ≤ slater`
    - **Counterexample:** $\mathrm{Lollipop}(9, 10)$ ($n = 19$, $s \le 2$, $\mathrm{burn} \ge 4 > 3$)

14. **`6f50a7e4`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_K37.lean`](../lean/GraffitiLean/AGF_K37.lean))
    - **Statement:** `(nontrivial) ⇒ vertex_cover_number ≤ ((35/18) · harmonic_index)`
    - **Counterexample:** $K_{37}$ ($n = 37, m = 666$, $H = 37/2$, $\tau \ge 36 > 1295/36$)

15. **`e1edb4ba` / `3ec844a4`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_Star14.lean`](../lean/GraffitiLean/AGF_Star14.lean))
    - **Statements:** `cograph ∧ tree ⇒ θ ≤ (11/12)·Z_c + 13/12` and `cograph ⇒ θ ≤ (7/9)·Z_c + 26/9`
    - **Counterexample:** Star $K_{1,14}$ ($n = 15$, $Z_c \le 14$, $\theta \ge 14$)

16. **`c6657d7f`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_P30.lean`](../lean/GraffitiLean/AGF_P30.lean))
    - **Statement:** `(((nontrivial) ∧ (K_4_free)) ∧ (claw_free)) ⇒ diameter ≤ (((43/15) · slater) + (4/15))`
    - **Counterexample:** Path $P_{30}$ ($n = 30$, $s \le 10$, $\mathrm{diam} \ge 29 > 434/15$)

17. **`ef014669` / `4f669df0` / `20bf7ad6` / `3852e887` / `7c300bcc`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_Combs.lean`](../lean/GraffitiLean/AGF_Combs.lean))
    - **Statements:** `chordal ⇒ Z ≤ (5/4)F_2 + 15/4`, `connected ∧ subcubic ⇒ Z ≤ (3/2)δ + 7/2`, `triangle_free ⇒ Z ≤ (4/3)F_2 + 14/3`, `connected ∧ subcubic ⇒ Z ≤ (2/3)nullity + 6`, `nontrivial ⇒ Z ≤ F_2 + 6`
    - **Counterexamples:** Comb graphs $\mathrm{Comb}_{12}, \mathrm{Comb}_{14}, \mathrm{Comb}_{16}$ ($F_2 = 1$, $\delta = 1$, $\mathrm{nullity}(\mathrm{Comb}_{14}) = 0$, $Z(\mathrm{Comb}_k) \ge k/2$)

## Also Refuted by Gallery (already flagged in `cegis_refuted.json` or `audit_top.json`)
- `9f4cd977`: `(((nontrivial) ∧ (claw_free)) ∧ (eulerian)) ⇒ min_maximal_matching_number ≤ (((8/13) · harmonic_index) + 2)` — witness $K_{15}$ ($\mu^* = 7 > 6.615$)
- `1c33a614`: `(((nontrivial) ∧ (cograph)) ∧ (eulerian)) ⇒ min_maximal_matching_number ≤ (((1/2) · minimum_degree) + 4)` — witness $K_{10,10}$ ($\mu^* = 10 > 9$)
- `fb8b2daf`: `(((nontrivial) ∧ (claw_free)) ∧ (eulerian)) ⇒ min_maximal_matching_number ≤ (((11/18) · matching_number) + (7/3))` — witness $K_{15}$ ($\mu^* = 7 > 6.611$)
