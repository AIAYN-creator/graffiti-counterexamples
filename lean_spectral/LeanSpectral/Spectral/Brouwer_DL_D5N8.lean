import LeanSpectral.Bridge
import LeanSpectral.Certs.Brouwer_DL_D5N8

open Matrix Finset GraffitiLean.Brouwer_DL_D5N8

namespace LeanSpectral.Brouwer_DL_D5N8

theorem dot_eq (x y : Fin 8 → ℤ) : dotVec x y = ∑ i, x i * y i := foldl_finRange _

theorem dlEntry_symm : ∀ u v : Fin 8, dlEntry u v = dlEntry v u := by decide

theorem quadForm_eq (x : Fin 8 → ℤ) : quadForm x = ∑ u, x u * ∑ v, dlEntry u v * x v := by
  unfold quadForm; simp only [foldl_finRange]

abbrev DL : Matrix (Fin 8) (Fin 8) ℝ := realMat dlEntry
theorem DL_isHermitian : DL.IsHermitian := realMat_isHermitian dlEntry dlEntry_symm

theorem DL_rayleigh_values :
    quadForm v0 = 6824 ∧ quadForm v1 = 44 ∧ quadForm v2 = 44 ∧ quadForm v3 = 160 ∧ quadForm v4 = 768 ∧
    dotVec v0 v0 = 216 ∧ dotVec v1 v1 = 2 ∧ dotVec v2 v2 = 2 ∧ dotVec v3 v3 = 8 ∧ dotVec v4 v4 = 44 := by
  decide

theorem brouwer_dl_refuted :
    (gTwoW : ℝ) / 2 + (Nat.choose 7 3 : ℝ) <
      ∑ j : Fin (Fintype.card (Fin 8)) with j.val < 5, DL_isHermitian.eigenvalues₀ j := by
  obtain ⟨h0, h1, h2, h3, h4, d0, d1, d2, d3, d4⟩ := DL_rayleigh_values
  refine lt_top_eigenvalues dlEntry dlEntry_symm dotVec dot_eq quadForm quadForm_eq
    ![v0, v1, v2, v3, v4] (by decide) (by decide) _ ?_
  rw [g_wiener_72]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    h0, h1, h2, h3, h4, d0, d1, d2, d3, d4]
  norm_num [Nat.choose]

theorem dqEntry_symm : ∀ u v : Fin 8, dqEntry u v = dqEntry v u := by decide

theorem dqQuadForm_eq (x : Fin 8 → ℤ) : dqQuadForm x = ∑ u, x u * ∑ v, dqEntry u v * x v := by
  unfold dqQuadForm; simp only [foldl_finRange]

abbrev DQ : Matrix (Fin 8) (Fin 8) ℝ := realMat dqEntry
theorem DQ_isHermitian : DQ.IsHermitian := realMat_isHermitian dqEntry dqEntry_symm

theorem DQ_rayleigh_values :
    dqQuadForm q0 = 752 ∧ dqQuadForm q1 = 40 ∧ dqQuadForm q2 = 40 ∧ dqQuadForm q3 = 570 ∧ dqQuadForm q4 = 576 ∧
    dotVec q0 q0 = 20 ∧ dotVec q1 q1 = 2 ∧ dotVec q2 q2 = 2 ∧ dotVec q3 q3 = 34 ∧ dotVec q4 q4 = 36 := by
  decide

theorem brouwer_dq_refuted :
    (gTwoW : ℝ) / 2 + (Nat.choose 7 3 : ℝ) <
      ∑ j : Fin (Fintype.card (Fin 8)) with j.val < 5, DQ_isHermitian.eigenvalues₀ j := by
  obtain ⟨h0, h1, h2, h3, h4, d0, d1, d2, d3, d4⟩ := DQ_rayleigh_values
  refine lt_top_eigenvalues dqEntry dqEntry_symm dotVec dot_eq dqQuadForm dqQuadForm_eq
    ![q0, q1, q2, q3, q4] (by decide) (by decide) _ ?_
  rw [g_wiener_72]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    h0, h1, h2, h3, h4, d0, d1, d2, d3, d4]
  norm_num [Nat.choose]

end LeanSpectral.Brouwer_DL_D5N8
