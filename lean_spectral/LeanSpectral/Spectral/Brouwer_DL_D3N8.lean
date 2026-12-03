import LeanSpectral.Bridge
import LeanSpectral.Certs.Brouwer_DL_D3N8

/-! 8-vertex diameter-3 graph: ∑_{i≤4} ∂_i^L > W + C(6,3) = 76 (Brouwer D^L refuted, D = 3). -/

open Matrix Finset GraffitiLean.Brouwer_DL_D3N8

namespace LeanSpectral.Brouwer_DL_D3N8

theorem dlEntry_symm : ∀ u v : Fin 8, dlEntry u v = dlEntry v u := by decide

theorem dot_eq (x y : Fin 8 → ℤ) : dotVec x y = ∑ i, x i * y i := foldl_finRange _

theorem quadForm_eq (x : Fin 8 → ℤ) : quadForm x = ∑ u, x u * ∑ v, dlEntry u v * x v := by
  unfold quadForm; simp only [foldl_finRange]

/-- The distance Laplacian `D^L` of the witness, as a real symmetric matrix. -/
abbrev DL : Matrix (Fin 8) (Fin 8) ℝ := realMat dlEntry

theorem DL_isHermitian : DL.IsHermitian := realMat_isHermitian dlEntry dlEntry_symm

theorem DL_rayleigh_values :
    quadForm v0 = 2950 ∧ quadForm v1 = 3212 ∧ quadForm v2 = 2664 ∧ quadForm v3 = 2664 ∧ dotVec v0 v0 = 146 ∧ dotVec v1 v1 = 160 ∧ dotVec v2 v2 = 148 ∧ dotVec v3 v3 = 148 := by decide

/-- **Brouwer D^L refuted on the diameter-3 graph on 8 vertices**: the sum of the 4 largest eigenvalues of `DL` exceeds
`W(G) + C(6, 3)` (with `W(G) = gTwoW / 2 = 56`). -/
theorem brouwer_dl_refuted :
    (gTwoW : ℝ) / 2 + (Nat.choose 6 3 : ℝ) <
      ∑ j : Fin (Fintype.card (Fin 8)) with j.val < 4, DL_isHermitian.eigenvalues₀ j := by
  obtain ⟨hquadForm0, hquadForm1, hquadForm2, hquadForm3, hdDL0, hdDL1, hdDL2, hdDL3⟩ := DL_rayleigh_values
  refine lt_top_eigenvalues dlEntry dlEntry_symm dotVec dot_eq quadForm quadForm_eq ![v0, v1, v2, v3]
    (by decide) (by decide) _ ?_
  rw [g_wiener_56]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hquadForm0, hquadForm1, hquadForm2, hquadForm3, hdDL0, hdDL1, hdDL2, hdDL3]
  norm_num [Nat.choose]

end LeanSpectral.Brouwer_DL_D3N8
