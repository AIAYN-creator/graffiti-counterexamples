import LeanSpectral.Bridge
import LeanSpectral.Certs.Brouwer_DL_D4N7

/-! K_3 - v - K_3: ∑_{i≤4} ∂_i^L > 66 and ∑_{i≤4} ρ_i^Q > 66 = W + C(6,3) (Brouwer D^L and D^Q refuted, D = 4, δ ≥ 2). -/

open Matrix Finset GraffitiLean.Brouwer_DL_D4N7

namespace LeanSpectral.Brouwer_DL_D4N7

theorem dlEntry_symm : ∀ u v : Fin 7, dlEntry u v = dlEntry v u := by decide

theorem dot_eq (x y : Fin 7 → ℤ) : dotVec x y = ∑ i, x i * y i := foldl_finRange _

theorem dqEntry_symm : ∀ u v : Fin 7, dqEntry u v = dqEntry v u := by decide

theorem quadForm_eq (x : Fin 7 → ℤ) : quadForm x = ∑ u, x u * ∑ v, dlEntry u v * x v := by
  unfold quadForm; simp only [foldl_finRange]

/-- The distance Laplacian `D^L` of the witness, as a real symmetric matrix. -/
abbrev DL : Matrix (Fin 7) (Fin 7) ℝ := realMat dlEntry

theorem DL_isHermitian : DL.IsHermitian := realMat_isHermitian dlEntry dlEntry_symm

theorem DL_rayleigh_values :
    quadForm v0 = 2464 ∧ quadForm v1 = 32 ∧ quadForm v2 = 32 ∧ quadForm v3 = 1176 ∧ dotVec v0 v0 = 108 ∧ dotVec v1 v1 = 2 ∧ dotVec v2 v2 = 2 ∧ dotVec v3 v3 = 84 := by decide

/-- **Brouwer D^L refuted on K_3 - v - K_3**: the sum of the 4 largest eigenvalues of `DL` exceeds
`W(G) + C(6, 3)` (with `W(G) = gTwoW / 2 = 46`). -/
theorem brouwer_dl_refuted :
    (gTwoW : ℝ) / 2 + (Nat.choose 6 3 : ℝ) <
      ∑ j : Fin (Fintype.card (Fin 7)) with j.val < 4, DL_isHermitian.eigenvalues₀ j := by
  obtain ⟨hquadForm0, hquadForm1, hquadForm2, hquadForm3, hdDL0, hdDL1, hdDL2, hdDL3⟩ := DL_rayleigh_values
  refine lt_top_eigenvalues dlEntry dlEntry_symm dotVec dot_eq quadForm quadForm_eq ![v0, v1, v2, v3]
    (by decide) (by decide) _ ?_
  rw [g_wiener_46]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hquadForm0, hquadForm1, hquadForm2, hquadForm3, hdDL0, hdDL1, hdDL2, hdDL3]
  norm_num [Nat.choose]

theorem dqQuadForm_eq (x : Fin 7 → ℤ) : dqQuadForm x = ∑ u, x u * ∑ v, dqEntry u v * x v := by
  unfold dqQuadForm; simp only [foldl_finRange]

/-- The distance signless Laplacian `D^Q` of the witness, as a real symmetric matrix. -/
abbrev DQ : Matrix (Fin 7) (Fin 7) ℝ := realMat dqEntry

theorem DQ_isHermitian : DQ.IsHermitian := realMat_isHermitian dqEntry dqEntry_symm

theorem DQ_rayleigh_values :
    dqQuadForm q0 = 520 ∧ dqQuadForm q1 = 28 ∧ dqQuadForm q2 = 28 ∧ dqQuadForm q3 = 66 ∧ dotVec q0 q0 = 19 ∧ dotVec q1 q1 = 2 ∧ dotVec q2 q2 = 2 ∧ dotVec q3 q3 = 6 := by decide

/-- **Brouwer D^Q refuted on K_3 - v - K_3**: the sum of the 4 largest eigenvalues of `DQ` exceeds
`W(G) + C(6, 3)` (with `W(G) = gTwoW / 2 = 46`). -/
theorem brouwer_dq_refuted :
    (gTwoW : ℝ) / 2 + (Nat.choose 6 3 : ℝ) <
      ∑ j : Fin (Fintype.card (Fin 7)) with j.val < 4, DQ_isHermitian.eigenvalues₀ j := by
  obtain ⟨hdqQuadForm0, hdqQuadForm1, hdqQuadForm2, hdqQuadForm3, hdDQ0, hdDQ1, hdDQ2, hdDQ3⟩ := DQ_rayleigh_values
  refine lt_top_eigenvalues dqEntry dqEntry_symm dotVec dot_eq dqQuadForm dqQuadForm_eq ![q0, q1, q2, q3]
    (by decide) (by decide) _ ?_
  rw [g_wiener_46]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hdqQuadForm0, hdqQuadForm1, hdqQuadForm2, hdqQuadForm3, hdDQ0, hdDQ1, hdDQ2, hdDQ3]
  norm_num [Nat.choose]

end LeanSpectral.Brouwer_DL_D4N7
