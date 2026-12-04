import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import LeanSpectral.KyFan

/-!
# General spectral bounds behind the Brouwer `D^L` / `D^Q` closures

Pure real-number / linear-algebra statements; no graph structure is used here.

1. **Cauchy–Schwarz in blocks.** For reals `λ₀, …, λ_{n-1}` with `∑ λᵢ = 2W` and `∑ λᵢ² = Q`, and
   `S = λ₀ + ⋯ + λ_{k-1}` (any `0 < k < n`):
   * `two_block`          : `S²/k + (2W - S)²/(n - k) ≤ Q`;
   * `two_block_explicit` : `S ≤ (2Wk + √(k (n-k) (nQ - 4W²))) / n`.

   With a separate first block `{λ₀}` (family `λ₀, …, λ_n`, `S = λ₀ + ⋯ + λ_k`, `0 < k < n`):
   * `three_block`          : `λ₀² + (S - λ₀)²/k + (2W - S)²/(n - k) ≤ Q`;
   * `three_block_explicit` : `S ≤ λ₀ + ((2W - λ₀) k + √(k (n-k) (n (Q - λ₀²) - (2W - λ₀)²))) / n`.

   No ordering of the `λᵢ` is needed: Cauchy–Schwarz holds for any blocks. The ordering only matters when
   `S` is read as the sum of the `k` largest eigenvalues. In the three-block bound, `λ₀` is the top eigenvalue
   itself; the hypothesis `λ₀ ≥ ρ` is not used, so put `λ₀ = ρ` when `ρ` is the spectral radius.

2. **Rayleigh–Ritz on a 2-dimensional subspace.**
   * `two_by_two_le` : if `s ≥ p`, `s ≥ r` and `(s - p)(s - r) ≥ q²`, then
     `s ≥ (p + r + √((p - r)² + 4q²)) / 2`, the larger root of the projected characteristic polynomial.
   * `rayleigh_ritz_pair` : if `vᵀMv ≤ s‖v‖²` for every `v` (`M` symmetric), then on any orthogonal pair `u, y`
     the compression `[[p, q], [q, r]]` (`p = uᵀMu/‖u‖²`, `r = yᵀMy/‖y‖²`, `q² = (uᵀMy)²/(‖u‖²‖y‖²)`) has its
     larger eigenvalue `≤ s`; also with `r` replaced by any `c ≤ r`.
   * `rayleigh_ritz_rowsum` : on `span(𝟏, x)`, with row sums `M𝟏 = 2x`, `∑ xᵢ = 2W`, `t̄ = 2W/n`,
     `V = ∑ (xᵢ - t̄)²  > 0` and `(x - t̄𝟏)ᵀ M (x - t̄𝟏) ≥ c·V`:
       `s ≥ (4W/n + c + √((4W/n - c)² + 16V/n)) / 2`.
     For `M = D^Q(G)`, `x` is the transmission vector and `W` the Wiener index. The inequality
     `(x - t̄𝟏)ᵀ D^Q (x - t̄𝟏) ≥ c·V`, e.g. with `c = n - 2`, is a **hypothesis** here; it is not proved.
   * `rayleigh_ritz_rowsum_eigenvalue` : the same bound for the largest eigenvalue `eigenvalues₀ 0` of a
     Hermitian `M`, via `KyFan.rayleigh_le_eigenvalues₀_zero`.
-/

open Finset Matrix

namespace LeanSpectral.BrouwerSpectralBounds

/-! ## 1. Cauchy–Schwarz in two and three blocks -/

/-- **Two blocks.** `S²/k + (2W - S)²/(n - k) ≤ Q` for `S = ∑_{i<k} λᵢ`. -/
theorem two_block (lam : ℕ → ℝ) {n k : ℕ} (hk : 0 < k) (hkn : k < n) {W Q : ℝ}
    (hsum : ∑ i ∈ range n, lam i = 2 * W) (hQ : ∑ i ∈ range n, lam i ^ 2 = Q) :
    (∑ i ∈ range k, lam i) ^ 2 / k + (2 * W - ∑ i ∈ range k, lam i) ^ 2 / ((n : ℝ) - k) ≤ Q := by
  have hs := sum_range_add_sum_Ico lam hkn.le
  have hq := sum_range_add_sum_Ico (fun i => lam i ^ 2) hkn.le
  have c1 := sq_sum_le_card_mul_sum_sq (s := range k) (f := lam)
  have c2 := sq_sum_le_card_mul_sum_sq (s := Ico k n) (f := lam)
  rw [card_range] at c1
  rw [Nat.card_Ico] at c2
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hkn.le]
  rw [hcast] at c2
  have e2 : 2 * W - ∑ i ∈ range k, lam i = ∑ i ∈ Ico k n, lam i := by linarith
  rw [e2, div_add_div _ _ hk'.ne' hnk.ne', div_le_iff₀ (mul_pos hk' hnk)]
  have : Q = ∑ i ∈ range k, lam i ^ 2 + ∑ i ∈ Ico k n, lam i ^ 2 := by rw [← hQ, hq]
  rw [this]
  nlinarith [c1, c2]

/-- **Two blocks, explicit.** `S ≤ (2Wk + √(k (n - k) (nQ - 4W²))) / n`. -/
theorem two_block_explicit (lam : ℕ → ℝ) {n k : ℕ} (hk : 0 < k) (hkn : k < n) {W Q : ℝ}
    (hsum : ∑ i ∈ range n, lam i = 2 * W) (hQ : ∑ i ∈ range n, lam i ^ 2 = Q) :
    ∑ i ∈ range k, lam i ≤
      (2 * W * k + Real.sqrt (k * ((n : ℝ) - k) * (n * Q - 4 * W ^ 2))) / n := by
  have h := two_block lam hk hkn hsum hQ
  set S := ∑ i ∈ range k, lam i
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  have hn : (0 : ℝ) < n := by linarith
  set m : ℝ := (n : ℝ) - k with hm
  have hn' : (n : ℝ) = k + m := by rw [hm]; ring
  -- clear denominators: `m S² + k (2W - S)² ≤ k m Q`
  have h1 : m * S ^ 2 + k * (2 * W - S) ^ 2 ≤ k * m * Q := by
    rw [div_add_div _ _ hk'.ne' hnk.ne', div_le_iff₀ (mul_pos hk' hnk)] at h
    linarith
  -- `(nS - 2Wk)² = n (m S² + k (2W - S)²) - 4W² k m`
  have key : (n * S - 2 * W * k) ^ 2 ≤ k * m * (n * Q - 4 * W ^ 2) := by
    have id : (n * S - 2 * W * k) ^ 2 = n * (m * S ^ 2 + k * (2 * W - S) ^ 2) - 4 * W ^ 2 * k * m := by
      rw [hn']; ring
    rw [id]
    nlinarith [h1, hn]
  have := (le_abs_self _).trans (Real.abs_le_sqrt key)
  rw [le_div_iff₀ hn]
  linarith

/-- **Three blocks** `{λ₀}`, `{λ₁, …, λ_k}`, `{λ_{k+1}, …, λ_n}`. -/
theorem three_block (lam : ℕ → ℝ) {n k : ℕ} (hk : 0 < k) (hkn : k < n) {W Q : ℝ}
    (hsum : ∑ i ∈ range (n + 1), lam i = 2 * W) (hQ : ∑ i ∈ range (n + 1), lam i ^ 2 = Q) :
    lam 0 ^ 2 + (∑ i ∈ range (k + 1), lam i - lam 0) ^ 2 / k +
      (2 * W - ∑ i ∈ range (k + 1), lam i) ^ 2 / ((n : ℝ) - k) ≤ Q := by
  rw [sum_range_succ'] at hsum hQ
  have h := two_block (fun i => lam (i + 1)) hk hkn (W := (2 * W - lam 0) / 2)
    (Q := Q - lam 0 ^ 2) (by linarith) (by linarith)
  rw [sum_range_succ']
  have e : 2 * ((2 * W - lam 0) / 2) - ∑ i ∈ range k, lam (i + 1) =
      2 * W - (∑ i ∈ range k, lam (i + 1) + lam 0) := by ring
  rw [e] at h
  simp only [add_sub_cancel_right]
  linarith

/-- **Three blocks, explicit.**
`S ≤ λ₀ + ((2W - λ₀) k + √(k (n - k) (n (Q - λ₀²) - (2W - λ₀)²))) / n`. -/
theorem three_block_explicit (lam : ℕ → ℝ) {n k : ℕ} (hk : 0 < k) (hkn : k < n) {W Q : ℝ}
    (hsum : ∑ i ∈ range (n + 1), lam i = 2 * W) (hQ : ∑ i ∈ range (n + 1), lam i ^ 2 = Q) :
    ∑ i ∈ range (k + 1), lam i ≤ lam 0 +
      ((2 * W - lam 0) * k + Real.sqrt (k * ((n : ℝ) - k) * (n * (Q - lam 0 ^ 2) - (2 * W - lam 0) ^ 2))) / n := by
  rw [sum_range_succ'] at hsum hQ
  have h := two_block_explicit (fun i => lam (i + 1)) hk hkn (W := (2 * W - lam 0) / 2)
    (Q := Q - lam 0 ^ 2) (by linarith) (by linarith)
  rw [sum_range_succ']
  have e1 : 2 * ((2 * W - lam 0) / 2) * (k : ℝ) = (2 * W - lam 0) * k := by ring
  have e2 : 4 * ((2 * W - lam 0) / 2) ^ 2 = (2 * W - lam 0) ^ 2 := by ring
  rw [e1, e2] at h
  linarith

/-! ## 2. Rayleigh–Ritz on a 2-dimensional subspace -/

/-- The larger root of `(t - p)(t - r) = q²` is at most `s` whenever `s ≥ p`, `s ≥ r`, `(s-p)(s-r) ≥ q²`. -/
theorem two_by_two_le {s p r q2 : ℝ} (hp : p ≤ s) (hr : r ≤ s) (hq : q2 ≤ (s - p) * (s - r)) :
    (p + r + Real.sqrt ((p - r) ^ 2 + 4 * q2)) / 2 ≤ s := by
  have h0 : 0 ≤ 2 * s - p - r := by linarith
  have : Real.sqrt ((p - r) ^ 2 + 4 * q2) ≤ 2 * s - p - r := by
    rw [Real.sqrt_le_left h0]
    nlinarith
  linarith

/-- A nonnegative binary quadratic form `A α² - 2Q αβ + C β²` has `Q² ≤ AC`. -/
theorem sq_le_of_binary_nonneg {A C Q : ℝ}
    (h : ∀ α β : ℝ, 0 ≤ A * α ^ 2 - 2 * Q * α * β + C * β ^ 2) : Q ^ 2 ≤ A * C := by
  have hA : 0 ≤ A := by simpa using h 1 0
  have hC : 0 ≤ C := by simpa using h 0 1
  have g1 := h Q A
  have g2 := h C Q
  rcases hA.lt_or_eq with hA | hA
  · nlinarith
  rcases hC.lt_or_eq with hC | hC
  · nlinarith
  have g3 := h 1 1
  have g4 := h 1 (-1)
  subst hA hC
  nlinarith

section matrix
variable {ι : Type*} [Fintype ι]

theorem dot_mulVec_symm {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (u y : ι → ℝ) :
    y ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- **Rayleigh–Ritz on `span(u, y)`.** If `vᵀMv ≤ s‖v‖²` for all `v` and `u ⊥ y` are nonzero, then
`s` dominates the larger eigenvalue of the compression of `M` to `span(u, y)`; `r` may be lowered to `c`. -/
theorem rayleigh_ritz_pair {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {s : ℝ}
    (hs : ∀ v : ι → ℝ, v ⬝ᵥ M *ᵥ v ≤ s * (v ⬝ᵥ v)) {u y : ι → ℝ} (huy : u ⬝ᵥ y = 0)
    (hu : 0 < u ⬝ᵥ u) (hy : 0 < y ⬝ᵥ y) {c : ℝ} (hc : c ≤ (y ⬝ᵥ M *ᵥ y) / (y ⬝ᵥ y)) :
    ((u ⬝ᵥ M *ᵥ u) / (u ⬝ᵥ u) + c +
      Real.sqrt (((u ⬝ᵥ M *ᵥ u) / (u ⬝ᵥ u) - c) ^ 2 +
        4 * ((u ⬝ᵥ M *ᵥ y) ^ 2 / ((u ⬝ᵥ u) * (y ⬝ᵥ y))))) / 2 ≤ s := by
  set a := u ⬝ᵥ u; set b := y ⬝ᵥ y
  set P := u ⬝ᵥ M *ᵥ u; set Q := u ⬝ᵥ M *ᵥ y; set R := y ⬝ᵥ M *ᵥ y
  have hyu : y ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huy
  have hQ' : y ⬝ᵥ M *ᵥ u = Q := dot_mulVec_symm hM u y
  -- the form on `α u + β y`
  have hform : ∀ α β : ℝ, 0 ≤ (s * a - P) * α ^ 2 - 2 * Q * α * β + (s * b - R) * β ^ 2 := by
    intro α β
    have := hs (α • u + β • y)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul] at this
    rw [huy, hyu, hQ'] at this
    nlinarith
  have hA : P ≤ s * a := by simpa using hform 1 0
  have hC : R ≤ s * b := by simpa using hform 0 1
  have hdisc := sq_le_of_binary_nonneg hform
  -- normalise
  have hp : P / a ≤ s := by rw [div_le_iff₀ hu]; linarith
  have hr : R / b ≤ s := by rw [div_le_iff₀ hy]; linarith
  have hq : Q ^ 2 / (a * b) ≤ (s - P / a) * (s - R / b) := by
    have e : (s - P / a) * (s - R / b) = (s * a - P) * (s * b - R) / (a * b) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hdisc (mul_pos hu hy).le
  apply two_by_two_le hp (hc.trans hr)
  calc Q ^ 2 / (a * b) ≤ (s - P / a) * (s - R / b) := hq
    _ ≤ (s - P / a) * (s - c) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- **Rayleigh–Ritz on `span(𝟏, x)` with row sums `M𝟏 = 2x`.**
With `∑ xᵢ = 2W`, `t̄ = 2W/n`, `y = x - t̄𝟏`, `V = ‖y‖² > 0` and `yᵀMy ≥ cV`:
`s ≥ (4W/n + c + √((4W/n - c)² + 16V/n)) / 2`. -/
theorem rayleigh_ritz_rowsum {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {s : ℝ}
    (hs : ∀ v : ι → ℝ, v ⬝ᵥ M *ᵥ v ≤ s * (v ⬝ᵥ v)) {x : ι → ℝ} {W : ℝ}
    (hrow : M *ᵥ (fun _ => (1 : ℝ)) = 2 • x) (hW : ∑ i, x i = 2 * W)
    (hV : 0 < ∑ i, (x i - 2 * W / Fintype.card ι) ^ 2) {c : ℝ}
    (hc : c * ∑ i, (x i - 2 * W / Fintype.card ι) ^ 2 ≤
      (fun i => x i - 2 * W / Fintype.card ι) ⬝ᵥ M *ᵥ (fun i => x i - 2 * W / Fintype.card ι)) :
    (4 * W / Fintype.card ι + c +
      Real.sqrt ((4 * W / Fintype.card ι - c) ^ 2 +
        16 * (∑ i, (x i - 2 * W / Fintype.card ι) ^ 2) / Fintype.card ι)) / 2 ≤ s := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set t := 2 * W / N
  set y : ι → ℝ := fun i => x i - t
  set V := ∑ i, (x i - t) ^ 2
  set one : ι → ℝ := fun _ => 1
  have hN : 0 < N := by
    rcases isEmpty_or_nonempty ι with h | h
    · exfalso; simp [V] at hV
    · have h := (Fintype.card_pos : 0 < Fintype.card ι)
      simp only [N]; exact_mod_cast h
  have hN0 : N ≠ 0 := hN.ne'
  have hNt : N * t = 2 * W := by simp only [t]; field_simp
  have hyV : y ⬝ᵥ y = V := by simp [y, V, dotProduct, sq]
  have hsumy : ∑ i, y i = 0 := by
    simp only [y, sum_sub_distrib, hW, sum_const, card_univ, nsmul_eq_mul]
    rw [← hNdef, hNt]; ring
  have h1y : one ⬝ᵥ y = 0 := by simp [one, dotProduct, hsumy]
  have h11 : one ⬝ᵥ one = N := by simp [one, dotProduct, N]
  have hP : one ⬝ᵥ M *ᵥ one = 4 * W := by
    rw [hrow]; simp [one, dotProduct, ← mul_sum, hW]; ring
  have hQ : one ⬝ᵥ M *ᵥ y = 2 * V := by
    rw [← dot_mulVec_symm hM, hrow]
    have : (2 • x) = fun i => 2 * (y i + t) := by funext i; simp [y]
    rw [this]
    simp only [dotProduct, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
    rw [show ∑ i, y i * 2 * y i = 2 * (y ⬝ᵥ y) by simp [dotProduct, mul_sum]; ring_nf]
    rw [hyV, hsumy]
    ring
  have hy0 : 0 < y ⬝ᵥ y := hyV ▸ hV
  have hc' : c ≤ (y ⬝ᵥ M *ᵥ y) / (y ⬝ᵥ y) := by rw [le_div_iff₀ hy0, hyV]; exact hc
  have := rayleigh_ritz_pair hM hs h1y (by rw [h11]; exact hN) hy0 hc'
  rw [hP, hQ, h11, hyV] at this
  convert this using 4
  field_simp
  ring

end matrix

/-- **Largest eigenvalue version.** For a Hermitian (real symmetric) `M` with `M𝟏 = 2x`, `∑ xᵢ = 2W`,
`V > 0` and `yᵀMy ≥ cV`, the top eigenvalue satisfies the 2×2 Rayleigh–Ritz bound. -/
theorem rayleigh_ritz_rowsum_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {x : ι → ℝ} {W : ℝ}
    (hrow : M *ᵥ (fun _ => (1 : ℝ)) = 2 • x) (hW : ∑ i, x i = 2 * W)
    (hV : 0 < ∑ i, (x i - 2 * W / Fintype.card ι) ^ 2) {c : ℝ}
    (hc : c * ∑ i, (x i - 2 * W / Fintype.card ι) ^ 2 ≤
      (fun i => x i - 2 * W / Fintype.card ι) ⬝ᵥ M *ᵥ (fun i => x i - 2 * W / Fintype.card ι))
    (h0 : 0 < Fintype.card ι) :
    (4 * W / Fintype.card ι + c +
      Real.sqrt ((4 * W / Fintype.card ι - c) ^ 2 +
        16 * (∑ i, (x i - 2 * W / Fintype.card ι) ^ 2) / Fintype.card ι)) / 2 ≤
      hM.eigenvalues₀ ⟨0, h0⟩ := by
  have hT : Mᵀ = M := by
    have := hM.eq
    rwa [conjTranspose, show (star : ℝ → ℝ) = id from rfl, map_id] at this
  refine rayleigh_ritz_rowsum hT (fun v => ?_) hrow hW hV hc
  by_cases hv : v = 0
  · subst hv; simp
  · have := KyFan.rayleigh_le_eigenvalues₀_zero hM hv
    rwa [div_le_iff₀ (KyFan.dotProduct_self_pos hv)] at this

end LeanSpectral.BrouwerSpectralBounds
