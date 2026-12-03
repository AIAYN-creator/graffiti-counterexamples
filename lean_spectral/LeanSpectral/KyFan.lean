import Mathlib.Analysis.Matrix.Spectrum

/-!
# Ky Fan variational principle (sum form)

For a real symmetric matrix `M` and pairwise orthogonal nonzero vectors `x 0, …, x (k-1)`,
the sum of the Rayleigh quotients `(x i ⬝ᵥ M *ᵥ x i) / (x i ⬝ᵥ x i)` is at most the sum of
the `k` largest eigenvalues of `M`.
-/

open Matrix Finset

namespace KyFan

/-! ## 1. A pure real-number lemma -/

/-- If `lam` is antitone on `Fin N` and `w j ∈ [0,1]` with `∑ w = k`, then
`∑ lam j * w j ≤ ∑_{j < k} lam j`. -/
theorem sum_mul_le_sum_top {N k : ℕ} (lam : Fin N → ℝ) (hlam : Antitone lam)
    (w : Fin N → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1)
    (hsum : ∑ j, w j = k) :
    ∑ j, lam j * w j ≤ ∑ j : Fin N with j.val < k, lam j := by
  -- `k ≤ N`
  have hkN : k ≤ N := by
    have h : ∑ j, w j ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ => hw1 j
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact_mod_cast hsum ▸ h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- all weights vanish
    have hz : ∀ j ∈ (univ : Finset (Fin N)), w j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw0 j).1 (by simpa using hsum)
    have : ∑ j, lam j * w j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
    simp [this]
  · set t : ℝ := lam ⟨k - 1, by omega⟩ with ht
    set S : Finset (Fin N) := univ.filter (fun j : Fin N => j.val < k) with hS
    set T : Finset (Fin N) := univ.filter (fun j : Fin N => ¬ j.val < k) with hT
    have hcard : (S.card : ℝ) = k := by
      have : S.card = min N k := by
        rw [hS]; exact Fin.card_filter_val_lt
      rw [this, min_eq_right hkN]
    have hsplit_lw : ∑ j, lam j * w j = ∑ j ∈ S, lam j * w j + ∑ j ∈ T, lam j * w j :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsplit_w : ∑ j, w j = ∑ j ∈ S, w j + ∑ j ∈ T, w j :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    -- top part: `t * (1 - w j) ≤ lam j * (1 - w j)`
    have h1 : ∑ j ∈ S, t * (1 - w j) ≤ ∑ j ∈ S, lam j * (1 - w j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j.val < k := (Finset.mem_filter.1 hj).2
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.2 (hw1 j))
      apply hlam
      show j.val ≤ k - 1
      omega
    -- bottom part: `lam j * w j ≤ t * w j`
    have h2 : ∑ j ∈ T, lam j * w j ≤ ∑ j ∈ T, t * w j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : ¬ j.val < k := (Finset.mem_filter.1 hj).2
      apply mul_le_mul_of_nonneg_right _ (hw0 j)
      apply hlam
      show k - 1 ≤ j.val
      omega
    have e1 : ∑ j ∈ S, t * (1 - w j) = t * (S.card - ∑ j ∈ S, w j) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp
    have e2 : ∑ j ∈ S, lam j * (1 - w j) = ∑ j ∈ S, lam j - ∑ j ∈ S, lam j * w j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e3 : ∑ j ∈ T, t * w j = t * ∑ j ∈ T, w j := by rw [Finset.mul_sum]
    rw [hcard] at e1
    rw [hsplit_w] at hsum
    have e4 : t * ((k : ℝ) - ∑ j ∈ S, w j) = t * ∑ j ∈ T, w j := by
      congr 1; linarith
    rw [hsplit_lw]
    linarith

/-! ## 2. Bessel's inequality for an orthogonal family, in `dotProduct` form -/

variable {n : Type*} [Fintype n]

theorem dotProduct_self_pos {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact lt_of_le_of_ne h0 (fun h => hv (dotProduct_self_eq_zero.1 h.symm))

/-- Bessel: for pairwise orthogonal nonzero `x i`,
`∑ (x i ⬝ᵥ v)^2 / (x i ⬝ᵥ x i) ≤ v ⬝ᵥ v`. -/
theorem bessel {k : ℕ} (x : Fin k → n → ℝ) (hx0 : ∀ i, x i ≠ 0)
    (hxo : Pairwise fun i j => x i ⬝ᵥ x j = 0) (v : n → ℝ) :
    ∑ i, (x i ⬝ᵥ v) ^ 2 / (x i ⬝ᵥ x i) ≤ v ⬝ᵥ v := by
  set a : Fin k → ℝ := fun i => (x i ⬝ᵥ v) / (x i ⬝ᵥ x i) with ha
  set p : n → ℝ := ∑ i, a i • x i with hp
  have hd : ∀ i, x i ⬝ᵥ x i ≠ 0 := fun i => (dotProduct_self_pos (hx0 i)).ne'
  set Sm := ∑ i, (x i ⬝ᵥ v) ^ 2 / (x i ⬝ᵥ x i) with hSm
  have hvp : v ⬝ᵥ p = Sm := by
    rw [hp, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, ha]
    field_simp
  have hxp : ∀ i, x i ⬝ᵥ p = a i * (x i ⬝ᵥ x i) := by
    intro i
    rw [hp, dotProduct_sum, Finset.sum_eq_single i]
    · rw [dotProduct_smul, smul_eq_mul]
    · intro l _ hli
      rw [dotProduct_smul, hxo (Ne.symm hli), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hpp : p ⬝ᵥ p = Sm := by
    conv_lhs => rw [hp]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, hxp, smul_eq_mul, ha]
    field_simp
  have hnn : 0 ≤ (v - p) ⬝ᵥ (v - p) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : (v - p) ⬝ᵥ (v - p) = v ⬝ᵥ v - 2 * (v ⬝ᵥ p) + p ⬝ᵥ p := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm p v]
    ring
  rw [hexp, hvp, hpp] at hnn
  linarith

/-! ## 3. Spectral facts in `dotProduct` form -/

variable [DecidableEq n] {M : Matrix n n ℝ}

/-- The eigenvectors of `M`, as plain functions `n → ℝ`. -/
noncomputable def u (hM : M.IsHermitian) (j : n) : n → ℝ := ⇑(hM.eigenvectorBasis j)

theorem u_rows (hM : M.IsHermitian) (a b : n) :
    ∑ j, u hM j a * u hM j b = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (Unitary.coe_mul_star_self hM.eigenvectorUnitary) a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.star_apply, u] using h

theorem u_orthonormal (hM : M.IsHermitian) (j l : n) :
    u hM j ⬝ᵥ u hM l = if j = l then 1 else 0 := by
  have h := congrFun (congrFun (Unitary.coe_star_mul_self hM.eigenvectorUnitary) j) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.star_apply, u, dotProduct] using h

theorem u_self (hM : M.IsHermitian) (j : n) : u hM j ⬝ᵥ u hM j = 1 := by
  simp [u_orthonormal]

theorem expand (hM : M.IsHermitian) (x : n → ℝ) :
    x = ∑ j, (u hM j ⬝ᵥ x) • u hM j := by
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ b, ∑ j, u hM j b * x b * u hM j a = x b * (if a = b then 1 else 0) := by
    intro b
    rw [← u_rows hM a b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [this]
  simp

theorem parseval (hM : M.IsHermitian) (x : n → ℝ) :
    ∑ j, (u hM j ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := by
  conv_rhs => arg 2; rw [expand hM x]
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x, sq]

theorem mulVec_u (hM : M.IsHermitian) (j : n) :
    M *ᵥ u hM j = hM.eigenvalues j • u hM j :=
  hM.mulVec_eigenvectorBasis j

theorem quad_form_eq (hM : M.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ M *ᵥ x = ∑ j, hM.eigenvalues j * (u hM j ⬝ᵥ x) ^ 2 := by
  conv_lhs => arg 2; rw [expand hM x]
  rw [mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, mulVec_u, smul_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm x]
  ring

/-! ## 4. Main theorem -/

/-- **Ky Fan's maximum principle** (sum of Rayleigh quotients over an orthogonal family). -/
theorem kyfan_sum_rayleigh_le (hM : M.IsHermitian) {k : ℕ} (x : Fin k → n → ℝ)
    (hx0 : ∀ i, x i ≠ 0) (hxo : Pairwise fun i j => x i ⬝ᵥ x j = 0) :
    ∑ i, (x i ⬝ᵥ M *ᵥ x i) / (x i ⬝ᵥ x i) ≤
      ∑ j : Fin (Fintype.card n) with j.val < k, hM.eigenvalues₀ j := by
  -- weights on the eigenbasis
  set w : n → ℝ := fun j => ∑ i, (x i ⬝ᵥ u hM j) ^ 2 / (x i ⬝ᵥ x i) with hw
  have hd : ∀ i, 0 < x i ⬝ᵥ x i := fun i => dotProduct_self_pos (hx0 i)
  have hw0 : ∀ j, 0 ≤ w j := fun j =>
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hd i).le
  have hw1 : ∀ j, w j ≤ 1 := fun j => by
    have := bessel x hx0 hxo (u hM j)
    rwa [u_self] at this
  have hwsum : ∑ j, w j = k := by
    rw [hw, Finset.sum_comm]
    have : ∀ i, ∑ j, (x i ⬝ᵥ u hM j) ^ 2 / (x i ⬝ᵥ x i) = 1 := by
      intro i
      rw [← Finset.sum_div]
      simp_rw [dotProduct_comm (x i)]
      rw [parseval hM (x i), div_self (hd i).ne']
    simp [this]
  have hlhs : ∑ i, (x i ⬝ᵥ M *ᵥ x i) / (x i ⬝ᵥ x i) = ∑ j, hM.eigenvalues j * w j := by
    simp_rw [quad_form_eq hM, hw, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_comm (x i) (u hM j)]
    ring
  -- transport to `Fin (card n)`
  set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  have hev : ∀ m, hM.eigenvalues (e m) = hM.eigenvalues₀ m := by
    intro m
    simp only [Matrix.IsHermitian.eigenvalues, he, Equiv.symm_apply_apply]
  have htrans : ∑ j, hM.eigenvalues j * w j = ∑ m, hM.eigenvalues₀ m * w (e m) := by
    rw [← Equiv.sum_comp e]
    simp_rw [hev]
  have hwsum' : ∑ m, w (e m) = k := by rw [Equiv.sum_comp e]; exact hwsum
  rw [hlhs, htrans]
  exact sum_mul_le_sum_top _ hM.eigenvalues₀_antitone (fun m => w (e m))
    (fun m => hw0 _) (fun m => hw1 _) hwsum'

omit [DecidableEq n] in
/-- Orthogonal families of nonzero vectors have at most `card n` members. -/
theorem card_le_of_orthogonal {k : ℕ} (x : Fin k → n → ℝ)
    (hx0 : ∀ i, x i ≠ 0) (hxo : Pairwise fun i j => x i ⬝ᵥ x j = 0) :
    k ≤ Fintype.card n := by
  have hli : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun v => x i ⬝ᵥ v) hg
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at h
    rw [Finset.sum_eq_single i (fun l _ hli => by rw [hxo (Ne.symm hli), mul_zero])
      (fun h => absurd (Finset.mem_univ i) h)] at h
    exact (mul_eq_zero.1 h).resolve_right (dotProduct_self_pos (hx0 i)).ne'
  simpa using hli.fintype_card_le_finrank

/-- The `k = 1` case: the Rayleigh quotient is at most the largest eigenvalue. -/
theorem rayleigh_le_eigenvalues₀_zero (hM : M.IsHermitian) {v : n → ℝ} (hv : v ≠ 0) :
    (v ⬝ᵥ M *ᵥ v) / (v ⬝ᵥ v) ≤
      hM.eigenvalues₀ ⟨0, Fintype.card_pos_iff.2
        (by by_contra h; exact hv (funext fun i => absurd ⟨i⟩ h))⟩ := by
  have h := kyfan_sum_rayleigh_le hM (k := 1) (fun _ => v) (fun _ => hv)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  convert h using 1
  rw [Finset.sum_eq_single_of_mem]
  · simp
  · intro j hj hj0
    exact absurd (Fin.ext (by simpa using (Finset.mem_filter.1 hj).2)) hj0

end KyFan

#print axioms KyFan.kyfan_sum_rayleigh_le
#print axioms KyFan.card_le_of_orthogonal
#print axioms KyFan.rayleigh_le_eigenvalues₀_zero
