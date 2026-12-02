# AutoGraphForge (`arXiv:2609.03478`, Sept 2026) — Refuted `status == "proposed"` Conjectures

Swept 386 unique `status == "proposed"` conjectures from `AutoGraphForge/results/cegis_results.json` (out of 6,522 total entries) against our parametric gallery (`search/agf_sweep_proposed.py`).

## Clean Refutations (not present in `cegis_refuted.json` or `audit_top.json`)

1. **`f10e68d1`** — **Formally verified in Lean 4** ([`lean/GraffitiLean/AGF_K88.lean`](../lean/GraffitiLean/AGF_K88.lean))
   - **Statement:** `(((nontrivial) ∧ (K_4_free)) ∧ (regular)) ⇒ min_maximal_matching_number ≤ ((4 · radius) + -1)`
   - **Counterexample:** $K_{8,8}$ ($n = 16, m = 64$, $8$-regular, triangle-free / $K_4$-free, $\mathrm{radius} = 2$)
   - **Violation:** $\mu^*(K_{8,8}) = 8 > 4(2) - 1 = 7$

2. **`97c6a202`**
   - **Statement:** `((nontrivial) ∧ (K_4_free)) ⇒ min_maximal_matching_number ≤ ((2 · diameter) + 7)`
   - **Counterexample:** $K_{12,12}$ ($n = 24, m = 144$, triangle-free / $K_4$-free, $\mathrm{diameter} = 2$)
   - **Violation:** $\mu^*(K_{12,12}) = 12 > 2(2) + 7 = 11$

3. **`c9330a46`**
   - **Statement:** `(((nontrivial) ∧ (connected)) ∧ (regular)) ⇒ min_maximal_matching_number ≤ ((2 · diameter) + 7)`
   - **Counterexample:** $K_{12,12}$ ($n = 24, m = 144$, connected, $12$-regular, $\mathrm{diameter} = 2$)
   - **Violation:** $\mu^*(K_{12,12}) = 12 > 2(2) + 7 = 11$

## Also Refuted by Gallery (already flagged in `cegis_refuted.json` or `audit_top.json`)
- `9f4cd977`: `(((nontrivial) ∧ (claw_free)) ∧ (eulerian)) ⇒ min_maximal_matching_number ≤ (((8/13) · harmonic_index) + 2)` — witness $K_{15}$ ($\mu^* = 7 > 6.615$)
- `1c33a614`: `(((nontrivial) ∧ (cograph)) ∧ (eulerian)) ⇒ min_maximal_matching_number ≤ (((1/2) · minimum_degree) + 4)` — witness $K_{10,10}$ ($\mu^* = 10 > 9$)
- `fb8b2daf`: `(((nontrivial) ∧ (claw_free)) ∧ (eulerian)) ⇒ min_maximal_matching_number ≤ (((11/18) · matching_number) + (7/3))` — witness $K_{15}$ ($\mu^* = 7 > 6.611$)
