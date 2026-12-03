import LeanSpectral.KyFan

/-!
# Bridge: integer Rayleigh certificates → eigenvalue lower bounds

The `Brouwer_*` certificates of `GraffitiLean` are pure-core `decide` proofs about an integer
symmetric matrix `E` (given entrywise), integer vectors, and `List.foldl`-based dot products and
quadratic forms. This file turns such data into a statement about the eigenvalues of the real
matrix `realMat E`, via `KyFan.kyfan_sum_rayleigh_le`.
-/

open Matrix Finset

namespace LeanSpectral

theorem foldl_add_eq {α : Type*} (f : α → ℤ) :
    ∀ (l : List α) (a : ℤ), l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum
  | [], a => by simp
  | b :: l, a => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_add_eq f l]; ring

theorem foldl_finRange {n : ℕ} (f : Fin n → ℤ) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i, f i := by
  rw [foldl_add_eq, zero_add, Fin.sum_univ_def]

variable {n : ℕ}

/-- The real matrix with integer entries `E u v`. -/
def realMat (E : Fin n → Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v => (E u v : ℝ)

/-- The real vector with integer entries `x i`. -/
def realVec (x : Fin n → ℤ) : Fin n → ℝ := fun i => (x i : ℝ)

theorem realMat_isHermitian (E : Fin n → Fin n → ℤ) (hE : ∀ u v, E u v = E v u) :
    (realMat E).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simp only [realMat, of_apply, star_trivial]
    exact_mod_cast hE j i

section
variable (dot : (Fin n → ℤ) → (Fin n → ℤ) → ℤ) (hdot : ∀ x y, dot x y = ∑ i, x i * y i)
include hdot

theorem dot_realVec (x y : Fin n → ℤ) : realVec x ⬝ᵥ realVec y = (dot x y : ℝ) := by
  rw [hdot]; simp [dotProduct, realVec]

theorem dot_comm' (x y : Fin n → ℤ) : dot x y = dot y x := by
  rw [hdot, hdot]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end

theorem quad_realVec (E : Fin n → Fin n → ℤ) (quad : (Fin n → ℤ) → ℤ)
    (hquad : ∀ x, quad x = ∑ u, x u * ∑ v, E u v * x v) (x : Fin n → ℤ) :
    realVec x ⬝ᵥ realMat E *ᵥ realVec x = (quad x : ℝ) := by
  rw [hquad]; simp [dotProduct, mulVec, realVec, realMat]

/-- **Ky Fan for integer certificates.** If `x 0, …, x (k-1)` are nonzero and pairwise orthogonal
integer vectors, the sum of their Rayleigh quotients for `realMat E` is at most the sum of the `k`
largest eigenvalues of `realMat E`. -/
theorem rayleigh_le_top_eigenvalues (E : Fin n → Fin n → ℤ) (hE : ∀ u v, E u v = E v u)
    (dot : (Fin n → ℤ) → (Fin n → ℤ) → ℤ) (hdot : ∀ x y, dot x y = ∑ i, x i * y i)
    (quad : (Fin n → ℤ) → ℤ) (hquad : ∀ x, quad x = ∑ u, x u * ∑ v, E u v * x v)
    {k : ℕ} (x : Fin k → Fin n → ℤ)
    (hx0 : ∀ i, dot (x i) (x i) ≠ 0) (hxo : ∀ i j, i < j → dot (x i) (x j) = 0) :
    ∑ i, (quad (x i) : ℝ) / (dot (x i) (x i) : ℝ) ≤
      ∑ j : Fin (Fintype.card (Fin n)) with j.val < k,
        (realMat_isHermitian E hE).eigenvalues₀ j := by
  have h := KyFan.kyfan_sum_rayleigh_le (realMat_isHermitian E hE) (fun i => realVec (x i))
    (fun i h0 => by
      apply hx0 i
      have := dot_realVec dot hdot (x i) (x i)
      rw [h0, zero_dotProduct] at this
      exact_mod_cast this.symm)
    (fun i j hij => by
      simp only [dot_realVec dot hdot, Int.cast_eq_zero]
      rcases lt_or_gt_of_ne hij with h | h
      · exact hxo i j h
      · rw [dot_comm' dot hdot]; exact hxo j i h)
  simpa only [dot_realVec dot hdot, quad_realVec E quad hquad] using h

/-- Strict version used by the certificates: a bound `B` strictly below the Rayleigh sum is
strictly below the sum of the `k` largest eigenvalues. -/
theorem lt_top_eigenvalues (E : Fin n → Fin n → ℤ) (hE : ∀ u v, E u v = E v u)
    (dot : (Fin n → ℤ) → (Fin n → ℤ) → ℤ) (hdot : ∀ x y, dot x y = ∑ i, x i * y i)
    (quad : (Fin n → ℤ) → ℤ) (hquad : ∀ x, quad x = ∑ u, x u * ∑ v, E u v * x v)
    {k : ℕ} (x : Fin k → Fin n → ℤ)
    (hx0 : ∀ i, dot (x i) (x i) ≠ 0) (hxo : ∀ i j, i < j → dot (x i) (x j) = 0)
    (B : ℝ) (hB : B < ∑ i, (quad (x i) : ℝ) / (dot (x i) (x i) : ℝ)) :
    B < ∑ j : Fin (Fintype.card (Fin n)) with j.val < k,
        (realMat_isHermitian E hE).eigenvalues₀ j :=
  lt_of_lt_of_le hB (rayleigh_le_top_eigenvalues E hE dot hdot quad hquad x hx0 hxo)

end LeanSpectral
