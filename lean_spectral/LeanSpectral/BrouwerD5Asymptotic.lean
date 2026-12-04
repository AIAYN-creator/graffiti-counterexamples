import LeanSpectral.BrouwerGraphBounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Brouwer `D^L` / `D^Q` for diameter `5`: the asymptotic range `n ≥ 21` / `n ≥ 22`

The closure in `conjectures/brouwer-distance-laplacian-d5-closure.md` handles large `n` as follows.
For a connected graph with all distances `≤ 5` write `G^{[≥j]}` for the graph joining `u, v` when `d(u,v) ≥ j`.
Then
* `D^L = (nI − J) + ∑_{j=2}^{5} L(G^{[≥j]})` and `D^Q = (n−2)I + J + ∑_{j=2}^{5} Q(G^{[≥j]})`;
* `W(G) = C(n,2) + ∑_{j=2}^{5} e(G^{[≥j]})`.
Ky Fan's inequality for a sum of symmetric matrices bounds the `r` largest eigenvalues of `D^L` by
`rn + ∑_j s_j`, where `s_j` is the sum of the `r` largest Laplacian eigenvalues of `G^{[≥j]}`. The classical
Brouwer theorem bounds `s_j ≤ e(G^{[≥j]}) + C(r+1,2)`. The remaining step is the polynomial inequality
`P₅^L(n,r) = rn − C(n,2) + 4C(r+1,2) − C(r+2,3) ≤ 0` for `n ≥ 21`, and `P₅^Q = P₅^L + (n − 2r) ≤ −9` for
`n ≥ 22`.

## What is proved here

* `P5L_nonpos`, `P5Q_le` : the two polynomial inequalities (for all `n`, `r` in range), unconditionally.
* `wiener2_eq` : the layer identity `2W = n(n−1) + ∑_{j=2}^{5} 2e(G^{[≥j]})` for any connected graph of diameter
  `≤ 5`, so `W` is not a hypothesis.
* `trans_le_5n_sub_25` and `wiener2_le` : in a 2-connected graph of diameter `≤ 5` on `n ≥ 10` vertices,
  every `Tr(v) ≤ 5n − 25`, hence `2W ≤ n(5n − 25)`.
* `brouwer_DL_D5` / `brouwer_DQ_D5` : no counterexample for `n ≥ 21` (`D^L`) and `n ≥ 22` (`D^Q`, strict).

## What is a hypothesis

The two spectral steps are **hypotheses** of `brouwer_DL_D5` / `brouwer_DQ_D5`; they are not proved in Lean:
* `hKF` : the Ky Fan bound for the decomposition above (needs the matrix identity and Ky Fan
  subadditivity of the sum of the `r` largest eigenvalues);
* `hBr` : the classical Brouwer bound `s_j ≤ e(G^{[≥j]}) + C(r+1,2)` (Laplacian for `D^L`, signless Laplacian
  for `D^Q`; arXiv:2606.12197, arXiv:2609.31355).
So these two theorems are a Lean check of the arithmetic and graph-counting part of the asymptotic argument.
The 2-connectivity and the ball bound `|B₂(u)| ≥ 5` are not needed for this step.
-/

open Finset SimpleGraph

namespace LeanSpectral.BrouwerD5Asymptotic

open LeanSpectral.BrouwerGraphBounds

/-! ## 1. The polynomial inequalities -/

/-- `6·P₅^L(n, r)`. -/
def P5L (n r : ℤ) : ℤ := 6 * r * n - 3 * n * (n - 1) + 12 * r * (r + 1) - r * (r + 1) * (r + 2)

/-- `6·P₅^Q(n, r) = 6·P₅^L(n, r) + 6(n − 2r)`. -/
def P5Q (n r : ℤ) : ℤ := P5L n r + 6 * (n - 2 * r)

/-- `P5L` decreases in `n` for `n ≥ r + 1`. -/
theorem P5L_mono {n m r : ℤ} (hm : r + 1 ≤ m) (hmn : m ≤ n) : P5L n r ≤ P5L m r := by
  unfold P5L
  have : 0 ≤ (n - m) * (3 * (n + m) - 6 * r - 3) := mul_nonneg (by omega) (by omega)
  nlinarith

theorem P5Q_mono {n m r : ℤ} (hm : r + 1 ≤ m) (hmn : m ≤ n) : P5Q n r ≤ P5Q m r := by
  unfold P5Q P5L
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · have : 0 ≤ (n - m) * (3 * (n + m) - 6 * r - 9) := mul_nonneg (by omega) (by omega)
    nlinarith

/-- **`P₅^L(n, r) ≤ 0` for `n ≥ 21`, `1 ≤ r ≤ n − 1`** (equality at `n = 21`, `r = 10`). -/
theorem P5L_nonpos {n r : ℤ} (hn : 21 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n - 1) : P5L n r ≤ 0 := by
  rcases le_or_gt r 19 with h | h
  · refine (P5L_mono (m := 21) (by omega) hn).trans ?_
    interval_cases r <;> decide
  · refine (P5L_mono (m := r + 1) le_rfl (by omega)).trans ?_
    unfold P5L
    have : 0 ≤ r * (r + 1) * (r - 13) := mul_nonneg (by positivity) (by omega)
    nlinarith

/-- **`P₅^Q(n, r) ≤ −9` for `n ≥ 22`, `1 ≤ r ≤ n − 1`.** -/
theorem P5Q_le {n r : ℤ} (hn : 22 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n - 1) : P5Q n r ≤ -54 := by
  rcases le_or_gt r 20 with h | h
  · refine (P5Q_mono (m := 22) (by omega) hn).trans ?_
    interval_cases r <;> decide
  · refine (P5Q_mono (m := r + 1) le_rfl (by omega)).trans ?_
    unfold P5Q P5L
    have : 0 ≤ r * (r + 1) * (r - 13) := mul_nonneg (by positivity) (by omega)
    nlinarith

/-! ## 2. Graph counting -/

section graph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Ordered pairs at distance `≥ j`; for `j ≥ 1` this is `2·e(G^{[≥j]})`. -/
noncomputable def pairsGe (j : ℕ) : ℕ := (univ.filter fun p : V × V => j ≤ G.dist p.1 p.2).card

/-- Twice the Wiener index: `2W = ∑_v Tr(v)`. -/
noncomputable def wiener2 : ℕ := ∑ v, trans G v

omit [DecidableEq V] in
theorem pairsGe_one (hconn : G.Connected) : pairsGe G 1 = Fintype.card V * (Fintype.card V - 1) := by
  have : (univ.filter fun p : V × V => 1 ≤ G.dist p.1 p.2) = univ.offDiag := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_offDiag, Nat.one_le_iff_ne_zero]
    constructor
    · intro h e; subst e; exact h dist_self
    · intro h; exact (hconn.pos_dist_of_ne h).ne'
  rw [pairsGe, this, offDiag_card, card_univ, Nat.mul_sub_one]

omit [DecidableEq V] in
/-- **Layer identity:** if all distances are `≤ D`, then `2W = ∑_{j=1}^{D} pairsGe j`. -/
theorem wiener2_eq_sum {D : ℕ} (hD : ∀ u v, G.dist u v ≤ D) :
    wiener2 G = ∑ j ∈ range D, pairsGe G (j + 1) := by
  have pt : ∀ d, d ≤ D → d = ∑ j ∈ range D, if j + 1 ≤ d then 1 else 0 := by
    intro d hd
    rw [sum_boole, Nat.cast_id]
    have : (range D).filter (fun j => j + 1 ≤ d) = range d := by
      ext j; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  have hp : ∀ j, pairsGe G (j + 1) = ∑ p : V × V, if j + 1 ≤ G.dist p.1 p.2 then 1 else 0 := by
    intro j; rw [sum_boole, Nat.cast_id]; rfl
  simp_rw [hp]
  rw [sum_comm, wiener2]
  simp_rw [BrouwerGraphBounds.trans]
  rw [← Fintype.sum_prod_type' (f := fun u v => G.dist u v)]
  exact sum_congr rfl fun p _ => pt _ (hD _ _)

omit [DecidableEq V] in
/-- **`D = 5`:** `2W = n(n−1) + ∑_{j=2}^{5} 2e(G^{[≥j]})`. -/
theorem wiener2_eq (hconn : G.Connected) (hD : ∀ u v, G.dist u v ≤ 5) :
    wiener2 G = Fintype.card V * (Fintype.card V - 1) + pairsGe G 2 + pairsGe G 3 + pairsGe G 4 +
      pairsGe G 5 := by
  rw [wiener2_eq_sum G hD, ← pairsGe_one G hconn]
  simp only [sum_range_succ, range_zero, sum_empty]; ring

/-- **`Tr(v) ≤ 5n − 25`** for every vertex of a 2-connected graph of diameter `≤ 5` on `n ≥ 10` vertices.
(For `ecc(v) = e` the bound `Tr(v) ≤ en − e²` of `trans_add_sq_le` is at most `5n − 25` once `n ≥ 10`.) -/
theorem trans_le_5n_sub_25 (h2 : IsTwoConnected G) (hD : ∀ u v, G.dist u v ≤ 5)
    (hn : 10 ≤ Fintype.card V) (v : V) : trans G v + 25 ≤ 5 * Fintype.card V := by
  obtain ⟨w, -, hw⟩ := exists_max_image univ (fun x => G.dist v x) ⟨v, mem_univ v⟩
  have h := trans_add_sq_le G h2 (v := v) (w := w) (D := G.dist v w) (fun x => hw x (mem_univ x)) rfl
  have he := hD v w
  set e := G.dist v w
  set n := Fintype.card V
  have h5 : (0 : ℤ) ≤ (5 - e) * (n - 5 - e) := mul_nonneg (by omega) (by omega)
  zify at h ⊢; nlinarith

/-- **Wiener bound:** `2W ≤ n(5n − 25)` (2-connected, diameter `≤ 5`, `n ≥ 10`). -/
theorem wiener2_le (h2 : IsTwoConnected G) (hD : ∀ u v, G.dist u v ≤ 5) (hn : 10 ≤ Fintype.card V) :
    wiener2 G + 25 * Fintype.card V ≤ 5 * Fintype.card V ^ 2 := by
  have := sum_le_sum fun v (_ : v ∈ univ) => trans_le_5n_sub_25 G h2 hD hn v
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_const, card_univ, smul_eq_mul] at this
  rw [wiener2]; nlinarith

/-! ## 3. The asymptotic closures (conditional on Ky Fan + classical Brouwer) -/

omit [DecidableEq V] in
/-- **Brouwer `D^L`, diameter `5`, `n ≥ 21`.** Let `S` be the sum of the `r` largest eigenvalues of `D^L(G)`
and `s j` that of `L(G^{[≥j]})`. Assuming the Ky Fan step `hKF` and the classical Brouwer bound `hBr`,
`S ≤ W + C(r+2, 3)`. -/
theorem brouwer_DL_D5 (hconn : G.Connected) (hD : ∀ u v, G.dist u v ≤ 5) (hn : 21 ≤ Fintype.card V)
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ Fintype.card V - 1) (S : ℝ) (s : ℕ → ℝ)
    (hKF : S ≤ r * Fintype.card V + (s 2 + s 3 + s 4 + s 5))
    (hBr : ∀ j ∈ Icc 2 5, s j ≤ (pairsGe G j : ℝ) / 2 + r * (r + 1) / 2) :
    S ≤ (wiener2 G : ℝ) / 2 + r * (r + 1) * (r + 2) / 6 := by
  have hW := wiener2_eq G hconn hD
  have hP := P5L_nonpos (n := Fintype.card V) (r := r) (by omega) (by omega) (by omega)
  have b2 := hBr 2 (by simp); have b3 := hBr 3 (by simp)
  have b4 := hBr 4 (by simp); have b5 := hBr 5 (by simp)
  have hW' : (wiener2 G : ℝ) = Fintype.card V * (Fintype.card V - 1) + pairsGe G 2 + pairsGe G 3 +
      pairsGe G 4 + pairsGe G 5 := by
    rw [hW]; push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]; ring
  have hP' : (P5L (Fintype.card V) r : ℝ) ≤ 0 := by exact_mod_cast hP
  unfold P5L at hP'; push_cast at hP'
  linarith

omit [DecidableEq V] in
/-- **Brouwer `D^Q`, diameter `5`, `n ≥ 22`** (strict, with margin `9`). Here `S` is the sum of the `k`
largest eigenvalues of `D^Q(G) = (n−2)I + J + ∑_j Q(G^{[≥j]})`, whose first part contributes `kn + (n − 2k)`,
and `s j` that of `Q(G^{[≥j]})`. -/
theorem brouwer_DQ_D5 (hconn : G.Connected) (hD : ∀ u v, G.dist u v ≤ 5) (hn : 22 ≤ Fintype.card V)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) (S : ℝ) (s : ℕ → ℝ)
    (hKF : S ≤ k * Fintype.card V + ((Fintype.card V : ℝ) - 2 * k) + (s 2 + s 3 + s 4 + s 5))
    (hBr : ∀ j ∈ Icc 2 5, s j ≤ (pairsGe G j : ℝ) / 2 + k * (k + 1) / 2) :
    S + 9 ≤ (wiener2 G : ℝ) / 2 + k * (k + 1) * (k + 2) / 6 := by
  have hW := wiener2_eq G hconn hD
  have hP := P5Q_le (n := Fintype.card V) (r := k) (by omega) (by omega) (by omega)
  have b2 := hBr 2 (by simp); have b3 := hBr 3 (by simp)
  have b4 := hBr 4 (by simp); have b5 := hBr 5 (by simp)
  have hW' : (wiener2 G : ℝ) = Fintype.card V * (Fintype.card V - 1) + pairsGe G 2 + pairsGe G 3 +
      pairsGe G 4 + pairsGe G 5 := by
    rw [hW]; push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]; ring
  have hP' : (P5Q (Fintype.card V) k : ℝ) ≤ -54 := by exact_mod_cast hP
  unfold P5Q P5L at hP'; push_cast at hP'
  linarith

end graph

end LeanSpectral.BrouwerD5Asymptotic
