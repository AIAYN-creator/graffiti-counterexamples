import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-!
# Regular graphs: `burning_number ≤ slater + 1`

For a finite `r`-regular simple graph `G` on `n` vertices,
`b(G) ≤ sl(G) + 1`, where `b` is the burning number and `sl` the Slater number.

Proof (maximal 2-packing). Let `P` be a maximum 2-packing (pairwise distance `≥ 3`).
* The closed neighbourhoods `N[p]`, `p ∈ P`, are pairwise disjoint and have `r + 1` vertices,
  so `|P| (r + 1) ≤ n ≤ sl(G) (r + 1)`.
* Every vertex is within distance `2` of `P` (maximality), so balls of radii `|P|+1, …, 2`
  centred at `P` cover `V`: `b ≤ |P| + 2`.
* If `|P| (r + 1) = n`, the `N[p]` partition `V` (perfect code): radii `|P|, …, 1` suffice and
  `b ≤ |P| + 1 ≤ sl + 1`. Otherwise `|P| < sl` and `b ≤ |P| + 2 ≤ sl + 1`.

Burning is taken in its covering form (Bonato–Janssen–Roshanbin): `G` burns in `k` rounds iff
`V` is covered by balls with pairwise distinct radii in `{0, …, k-1}`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LeanSpectral.BurningSlater

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` can be burned in `k` rounds (covering formulation): some centres `S` with pairwise
distinct radii `ρ s < k` have balls covering `V`. -/
def Burns (k : ℕ) : Prop :=
  ∃ (S : Finset V) (ρ : V → ℕ), Set.InjOn ρ S ∧ (∀ s ∈ S, ρ s < k) ∧
    ∀ v, ∃ s ∈ S, G.edist s v ≤ ρ s

/-- Burning number. -/
noncomputable def burningNumber : ℕ := sInf {k | Burns G k}

/-- Slater number: least `k` such that some `k` vertices satisfy `k + (sum of degrees) ≥ n`
(equivalently `k + d₁ + ⋯ + d_k ≥ n` with the degrees sorted decreasingly). -/
noncomputable def slater : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ Fintype.card V ≤ k + ∑ v ∈ S, G.degree v}

/-- 2-packing: distinct members are at distance `≥ 3`. -/
def IsPacking (P : Finset V) : Prop := ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 2 < G.edist a b

/-- Closed neighbourhood. -/
def cnbr (v : V) : Finset V := insert v (G.neighborFinset v)

variable {G}

theorem burns_mono {k k' : ℕ} (h : k ≤ k') : Burns G k → Burns G k' := by
  rintro ⟨S, ρ, hinj, hlt, hcov⟩
  exact ⟨S, ρ, hinj, fun s hs => (hlt s hs).trans_le h, hcov⟩

theorem edist_le_one_of_mem_cnbr {p w : V} (h : w ∈ cnbr G p) : G.edist p w ≤ 1 := by
  rcases Finset.mem_insert.1 h with rfl | h
  · simp
  · exact SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl ((G.mem_neighborFinset _ _).1 h))

theorem card_cnbr {r : ℕ} (hr : G.IsRegularOfDegree r) (v : V) : (cnbr G v).card = r + 1 := by
  rw [cnbr, card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree, hr.degree_eq]

theorem packing_disjoint {P : Finset V} (hP : IsPacking G P) :
    (P : Set V).PairwiseDisjoint (cnbr G) := by
  intro a ha b hb hab
  rw [Function.onFun, Finset.disjoint_left]
  intro w hwa hwb
  have h2 : G.edist a b ≤ 2 :=
    calc G.edist a b ≤ G.edist a w + G.edist w b := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (edist_le_one_of_mem_cnbr hwa)
          (by rw [SimpleGraph.edist_comm]; exact edist_le_one_of_mem_cnbr hwb)
      _ = 2 := one_add_one_eq_two
  exact absurd (hP a ha b hb hab) (not_lt.2 h2)

theorem card_biUnion_cnbr {r : ℕ} (hr : G.IsRegularOfDegree r) {P : Finset V}
    (hP : IsPacking G P) : (P.biUnion (cnbr G)).card = P.card * (r + 1) := by
  rw [card_biUnion (packing_disjoint hP), Finset.sum_congr rfl (fun p _ => card_cnbr hr p),
    sum_const, smul_eq_mul]

theorem exists_max_packing :
    ∃ P, IsPacking G P ∧ ∀ Q, IsPacking G Q → Q.card ≤ P.card := by
  classical
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset V)).filter (IsPacking G)) Finset.card
    ⟨∅, by simp [IsPacking]⟩
  exact ⟨P, (Finset.mem_filter.1 hP).2, fun Q hQ => hmax Q (by simp [hQ])⟩

theorem max_packing_near {P : Finset V} (hP : IsPacking G P)
    (hmax : ∀ Q, IsPacking G Q → Q.card ≤ P.card) (v : V) : ∃ p ∈ P, G.edist p v ≤ 2 := by
  by_contra h
  push Not at h
  have hv : v ∉ P := fun hv => by simpa using h v hv
  have hQ : IsPacking G (insert v P) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact absurd rfl hab
    · rw [SimpleGraph.edist_comm]; exact h b hb'
    · exact h a ha'
    · exact hP a ha' b hb' hab
  have := hmax _ hQ
  rw [card_insert_of_notMem hv] at this
  omega

/-- If every vertex is within distance `c` of `P`, then `G` burns in `|P| + c` rounds. -/
theorem burns_of_cover {P : Finset V} {c : ℕ} (hcov : ∀ v, ∃ p ∈ P, G.edist p v ≤ (c : ℕ∞)) :
    Burns G (P.card + c) := by
  classical
  let e := P.equivFin
  refine ⟨P, fun v => if h : v ∈ P then (e ⟨v, h⟩ : ℕ) + c else 0, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    simp only [ha, hb, dite_true] at hab
    have : e ⟨a, ha⟩ = e ⟨b, hb⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (e.injective this)
  · intro s hs
    simp only [hs, dite_true]
    have := (e ⟨s, hs⟩).isLt
    omega
  · intro v
    obtain ⟨p, hp, hd⟩ := hcov v
    refine ⟨p, hp, ?_⟩
    simp only [hp, dite_true]
    exact hd.trans (by exact_mod_cast Nat.le_add_left c _)

/-- **Core statement.** An `r`-regular graph on `n ≤ s (r + 1)` vertices burns in `s + 1` rounds. -/
theorem regular_burns {r : ℕ} (hr : G.IsRegularOfDegree r) {s : ℕ}
    (hs : Fintype.card V ≤ s * (r + 1)) : Burns G (s + 1) := by
  obtain ⟨P, hP, hmax⟩ := exists_max_packing (G := G)
  have hle : P.card * (r + 1) ≤ Fintype.card V := by
    rw [← card_biUnion_cnbr hr hP]; exact card_le_univ _
  by_cases heq : P.card * (r + 1) = Fintype.card V
  · -- perfect code: the closed neighbourhoods of `P` partition `V`
    have hU : P.biUnion (cnbr G) = univ :=
      eq_univ_of_card _ (by rw [card_biUnion_cnbr hr hP, heq])
    have hcov : ∀ v, ∃ p ∈ P, G.edist p v ≤ 1 := by
      intro v
      have hv : v ∈ P.biUnion (cnbr G) := hU ▸ mem_univ v
      obtain ⟨p, hp, hpv⟩ := mem_biUnion.1 hv
      exact ⟨p, hp, edist_le_one_of_mem_cnbr hpv⟩
    have hPs : P.card ≤ s := Nat.le_of_mul_le_mul_right (heq ▸ hs) (Nat.succ_pos r)
    exact burns_mono (by omega) (burns_of_cover (P := P) (c := 1) (fun v => by
      obtain ⟨p, hp, h⟩ := hcov v; exact ⟨p, hp, by exact_mod_cast h⟩))
  · have hPs : P.card < s :=
      Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le (lt_of_le_of_ne hle heq) hs)
    exact burns_mono (by omega) (burns_of_cover (P := P) (c := 2) (fun v => by
      obtain ⟨p, hp, h⟩ := max_packing_near hP hmax v; exact ⟨p, hp, by exact_mod_cast h⟩))

/-- For `r`-regular graphs, `n ≤ sl(G) (r + 1)`, i.e. `sl(G) ≥ ⌈n / (r + 1)⌉`. -/
theorem card_le_slater_mul {r : ℕ} (hr : G.IsRegularOfDegree r) :
    Fintype.card V ≤ slater G * (r + 1) := by
  have hne : {k | ∃ S : Finset V, S.card = k ∧
      Fintype.card V ≤ k + ∑ v ∈ S, G.degree v}.Nonempty :=
    ⟨Fintype.card V, univ, card_univ, Nat.le_add_right _ _⟩
  obtain ⟨S, hS, h⟩ := Nat.sInf_mem hne
  have hsum : ∑ v ∈ S, G.degree v = S.card * r := by simp [hr.degree_eq]
  rw [hsum, hS] at h
  unfold slater
  rw [mul_add_one]
  linarith

/-- **Theorem.** For every finite regular graph, `burning_number ≤ slater + 1`. -/
theorem burningNumber_le_slater_add_one {r : ℕ} (hr : G.IsRegularOfDegree r) :
    burningNumber G ≤ slater G + 1 :=
  Nat.sInf_le (regular_burns hr (card_le_slater_mul hr))

end LeanSpectral.BurningSlater
