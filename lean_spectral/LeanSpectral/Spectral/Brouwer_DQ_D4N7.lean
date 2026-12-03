import LeanSpectral.Bridge
import LeanSpectral.Certs.Brouwer_DQ_D4N7

/-! Spider S_{2,2,2}: ∑_{i≤4} ρ_i^Q > W + C(6,3) = 68 (Brouwer D^Q refuted, D = 4). -/

open Matrix Finset GraffitiLean.Brouwer_DQ_D4N7

namespace LeanSpectral.Brouwer_DQ_D4N7

theorem dqEntry_symm : ∀ u v : Fin 7, dqEntry u v = dqEntry v u := by decide

theorem dot_eq (x y : Fin 7 → ℤ) : dotVec x y = ∑ i, x i * y i := foldl_finRange _

theorem quadForm_eq (x : Fin 7 → ℤ) : quadForm x = ∑ u, x u * ∑ v, dqEntry u v * x v := by
  unfold quadForm; simp only [foldl_finRange]

/-- The distance signless Laplacian `D^Q` of the witness, as a real symmetric matrix. -/
abbrev DQ : Matrix (Fin 7) (Fin 7) ℝ := realMat dqEntry

theorem DQ_isHermitian : DQ.IsHermitian := realMat_isHermitian dqEntry dqEntry_symm

theorem DQ_rayleigh_values :
    quadForm v0 = 3129 ∧ quadForm v1 = 140 ∧ quadForm v2 = 420 ∧ quadForm v3 = 1245 ∧ dotVec v0 v0 = 106 ∧ dotVec v1 v1 = 10 ∧ dotVec v2 v2 = 30 ∧ dotVec v3 v3 = 102 := by decide

/-- **Brouwer D^Q refuted on the spider S_{2,2,2}**: the sum of the 4 largest eigenvalues of `DQ` exceeds
`W(G) + C(6, 3)` (with `W(G) = gTwoW / 2 = 48`). -/
theorem brouwer_dq_refuted :
    (gTwoW : ℝ) / 2 + (Nat.choose 6 3 : ℝ) <
      ∑ j : Fin (Fintype.card (Fin 7)) with j.val < 4, DQ_isHermitian.eigenvalues₀ j := by
  obtain ⟨hquadForm0, hquadForm1, hquadForm2, hquadForm3, hdDQ0, hdDQ1, hdDQ2, hdDQ3⟩ := DQ_rayleigh_values
  refine lt_top_eigenvalues dqEntry dqEntry_symm dotVec dot_eq quadForm quadForm_eq ![v0, v1, v2, v3]
    (by decide) (by decide) _ ?_
  rw [g_wiener_48]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hquadForm0, hquadForm1, hquadForm2, hquadForm3, hdDQ0, hdDQ1, hdDQ2, hdDQ3]
  norm_num [Nat.choose]

end LeanSpectral.Brouwer_DQ_D4N7
