import LeanSpectral.Bridge
import LeanSpectral.Certs.Brouwer_DQ_Tadpole33

/-! Tadpole(3,3): ∑_{i≤3} ρ_i^Q > W + C(5,3) = 41 (Brouwer D^Q refuted, k = 3). -/

open Matrix Finset GraffitiLean.Brouwer_DQ_Tadpole33

namespace LeanSpectral.Brouwer_DQ_Tadpole33

theorem E_symm : ∀ u v : Fin 6, dqEntry u v = dqEntry v u := by decide

theorem dot_eq (x y : Fin 6 → ℤ) : dotVec x y = ∑ i, x i * y i := foldl_finRange _

theorem quad_eq (x : Fin 6 → ℤ) : quadForm x = ∑ u, x u * ∑ v, dqEntry u v * x v := by
  unfold quadForm; simp only [foldl_finRange]

/-- The distance signless Laplacian `D^Q` of Tadpole(3,3), as a real symmetric matrix. -/
abbrev DQ : Matrix (Fin 6) (Fin 6) ℝ := realMat dqEntry

theorem DQ_isHermitian : DQ.IsHermitian := realMat_isHermitian dqEntry E_symm

theorem rayleigh_values :
    quadForm t0 = 2082 ∧ quadForm t1 = 8948492 ∧ quadForm t2 = 20 ∧
    dotVec t0 t0 = 95 ∧ dotVec t1 t1 = 846830 ∧ dotVec t2 t2 = 2 := by decide

/-- **Brouwer D^Q refuted on Tadpole(3,3)**: the sum of the 3 largest eigenvalues of `D^Q`
exceeds `W(G) + C(5,3)` (with `W(G) = tadTwoW / 2 = 31`). -/
theorem brouwer_dq_refuted :
    (tadTwoW : ℝ) / 2 + (Nat.choose 5 3 : ℝ) <
      ∑ j : Fin (Fintype.card (Fin 6)) with j.val < 3, DQ_isHermitian.eigenvalues₀ j := by
  obtain ⟨q0, q1, q2, d0, d1, d2⟩ := rayleigh_values
  refine lt_top_eigenvalues dqEntry E_symm dotVec dot_eq quadForm quad_eq ![t0, t1, t2]
    (by decide) (by decide) _ ?_
  rw [tad_wiener_31]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, q0, q1, q2, d0, d1, d2]
  norm_num [Nat.choose]

end LeanSpectral.Brouwer_DQ_Tadpole33
