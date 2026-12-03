import LeanSpectral.Bridge
import LeanSpectral.Certs.Brouwer_DL_Barbell33

/-! Barbell K_3 - K_3: ∑_{i≤3} ∂_i^L > W + C(5,3) = 37 (Brouwer D^L refuted, D = 3, δ = 2). -/

open Matrix Finset GraffitiLean.Brouwer_DL_Barbell33

namespace LeanSpectral.Brouwer_DL_Barbell33

theorem dlEntry_symm : ∀ u v : Fin 6, dlEntry u v = dlEntry v u := by decide

theorem dot_eq (x y : Fin 6 → ℤ) : dotVec x y = ∑ i, x i * y i := foldl_finRange _

theorem quadForm_eq (x : Fin 6 → ℤ) : quadForm x = ∑ u, x u * ∑ v, dlEntry u v * x v := by
  unfold quadForm; simp only [foldl_finRange]

/-- The distance Laplacian `D^L` of the witness, as a real symmetric matrix. -/
abbrev DL : Matrix (Fin 6) (Fin 6) ℝ := realMat dlEntry

theorem DL_isHermitian : DL.IsHermitian := realMat_isHermitian dlEntry dlEntry_symm

theorem DL_rayleigh_values :
    quadForm b0 = 580 ∧ quadForm b1 = 22 ∧ quadForm b2 = 22 ∧ dotVec b0 b0 = 38 ∧ dotVec b1 b1 = 2 ∧ dotVec b2 b2 = 2 := by decide

/-- **Brouwer D^L refuted on the barbell K_3 - K_3**: the sum of the 3 largest eigenvalues of `DL` exceeds
`W(G) + C(5, 3)` (with `W(G) = bbTwoW / 2 = 27`). -/
theorem brouwer_dl_refuted :
    (bbTwoW : ℝ) / 2 + (Nat.choose 5 3 : ℝ) <
      ∑ j : Fin (Fintype.card (Fin 6)) with j.val < 3, DL_isHermitian.eigenvalues₀ j := by
  obtain ⟨hquadForm0, hquadForm1, hquadForm2, hdDL0, hdDL1, hdDL2⟩ := DL_rayleigh_values
  refine lt_top_eigenvalues dlEntry dlEntry_symm dotVec dot_eq quadForm quadForm_eq ![b0, b1, b2]
    (by decide) (by decide) _ ?_
  rw [bb_wiener_27]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hquadForm0, hquadForm1, hquadForm2, hdDL0, hdDL1, hdDL2]
  norm_num [Nat.choose]

end LeanSpectral.Brouwer_DL_Barbell33
