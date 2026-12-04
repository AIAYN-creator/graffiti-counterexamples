import LeanSpectral.RevRefutations

/-!
# Reverse implications `(inequality) ⇒ ¬tree` refuted by small trees

Found by the exhaustive sweep of all trees on `n ≤ 14` vertices (`agf_degen/sweep_small.py`) and re-checked
independently with the brute-force GraphCalc definitions (`agf_degen/verify_small.py`).

Witness `T₁₀` (graph6 `IpCa?C@?_`): the tree on `Fin 10` with edges
`0-1, 0-2, 1-6, 2-3, 2-5, 3-4, 6-7, 6-9, 7-8`.

* `fc9f0a3c` : `total_domination_number < matching_number ⇒ ¬tree`   (`γₜ = 4 < 5 = ν`)
* `7b070024` : `total_domination_number < vertex_cover_number ⇒ ¬tree` (`γₜ = 4 < 5 = τ`)

Only witnesses are needed for `γₜ ≤ 4` and `ν ≥ 5`; `τ ≥ 5` because a cover meets the five disjoint edges of that perfect matching.
-/

open Finset SimpleGraph

namespace LeanSpectral.SmallTreeRefutations

open LeanSpectral.GraphCalcDom LeanSpectral.NarrowRefutations LeanSpectral.RevRefutations

/-! ## Graphs given by an edge list -/

/-- The simple graph on `Fin n` whose edges are the (unordered) pairs of `E`. -/
def ofEdges (n : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (E : List (ℕ × ℕ)) : DecidableRel (ofEdges n E).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)))

/-- A graph on `Fin (n+1)` in which every nonzero vertex has a neighbour with a smaller label is connected. -/
theorem connected_of_parent {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (h : ∀ v : Fin (n + 1), v ≠ 0 → ∃ u : Fin (n + 1), u.val < v.val ∧ G.Adj u v) : G.Connected := by
  have key : ∀ k, ∀ v : Fin (n + 1), v.val = k → G.Reachable 0 v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      by_cases h0 : v = 0
      · subst h0; exact Reachable.refl _
      · obtain ⟨u, hu, hadj⟩ := h v h0
        exact (ih u.val (hv ▸ hu) u rfl).trans hadj.reachable
  exact ⟨fun u v => (key _ u rfl).symm.trans (key _ v rfl)⟩

/-! ## Matching and vertex cover numbers (GraphCalc `matching_number`, `vertex_cover_number`) -/

section defs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A matching, as a set of ordered pairs: every pair is an edge, distinct pairs share no endpoint. -/
def IsMatching (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, G.Adj e.1 e.2) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

/-- Maximum size of a matching. -/
noncomputable def matchingNumber : ℕ := sSup {k | ∃ M : Finset (V × V), M.card = k ∧ IsMatching G M}

def IsVertexCover (S : Finset V) : Prop := ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S

/-- Minimum size of a vertex cover. -/
noncomputable def vertexCoverNumber : ℕ := sInf {k | ∃ S : Finset V, S.card = k ∧ IsVertexCover G S}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem le_matchingNumber {M : Finset (V × V)} (hM : IsMatching G M) : M.card ≤ matchingNumber G :=
  le_csSup ⟨Fintype.card (V × V), fun _ ⟨N, hN, _⟩ => hN ▸ card_le_univ N⟩ ⟨M, rfl, hM⟩

end defs

/-! ## The witness tree `T₁₀` -/

def tE : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 6), (2, 3), (2, 5), (3, 4), (6, 7), (6, 9), (7, 8)]

/-- `T₁₀`, graph6 `IpCa?C@?_`. -/
abbrev T10 : SimpleGraph (Fin 10) := ofEdges 10 tE

theorem T10_connected : T10.Connected := connected_of_parent T10 (by decide +kernel)

theorem T10_isTree : T10.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨T10_connected, ?_⟩
  have hs := sum_degrees_eq_twice_card_edges T10
  have hsum : ∑ v, T10.degree v = 18 := by decide +kernel
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  omega

/-- `{2, 3, 6, 7}` is a total dominating set, so `γₜ(T₁₀) ≤ 4`. -/
theorem totalDomination_T10_le : totalDominationNumber T10 ≤ 4 :=
  Nat.sInf_le ⟨{2, 3, 6, 7}, by decide, by unfold IsTotalDominating; decide +kernel⟩

/-- The perfect matching `{3-4, 2-5, 7-8, 6-9, 0-1}`, so `ν(T₁₀) ≥ 5`. -/
theorem matching_T10_ge : 5 ≤ matchingNumber T10 := by
  have h : IsMatching T10 {((3 : Fin 10), (4 : Fin 10)), (2, 5), (7, 8), (6, 9), (0, 1)} := by
    unfold IsMatching; decide +kernel
  have := le_matchingNumber T10 h
  rwa [show ({((3 : Fin 10), (4 : Fin 10)), (2, 5), (7, 8), (6, 9), (0, 1)} : Finset (Fin 10 × Fin 10)).card = 5
    from by decide] at this

/-- A set meeting five pairwise disjoint pairs has at least five elements. -/
theorem five_le_of_hits {a b : Fin 5 → Fin 10} (k1 : ∀ i j, a i = a j → i = j) (k2 : ∀ i j, a i ≠ b j)
    (k4 : ∀ i j, b i = b j → i = j) {S : Finset (Fin 10)} (h : ∀ i, a i ∈ S ∨ b i ∈ S) : 5 ≤ S.card := by
  classical
  let g : Fin 5 → Fin 10 := fun i => if a i ∈ S then a i else b i
  have hgS : ∀ i, g i ∈ S := fun i => by
    by_cases hi : a i ∈ S
    · simp only [g, hi, ↓reduceIte]
    · simp only [g, hi, ↓reduceIte]; exact (h i).resolve_left hi
  have hinj : Function.Injective g := by
    intro i j hij
    by_cases hi : a i ∈ S <;> by_cases hj : a j ∈ S <;> simp only [g, hi, hj, ↓reduceIte] at hij
    · exact k1 i j hij
    · exact absurd hij (k2 i j)
    · exact absurd hij.symm (k2 j i)
    · exact k4 i j hij
  calc 5 = (univ.image g).card := by rw [card_image_of_injective _ hinj]; simp
    _ ≤ S.card := card_le_card fun x hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.1 hx; exact hgS i

def ma : Fin 5 → Fin 10 := ![3, 2, 7, 6, 0]
def mb : Fin 5 → Fin 10 := ![4, 5, 8, 9, 1]

/-- Every vertex cover hits the five disjoint edges of the perfect matching, so `τ(T₁₀) ≥ 5`. -/
theorem vertexCover_T10_ge : 5 ≤ vertexCoverNumber T10 := by
  apply le_csInf ⟨10, show ∃ S : Finset (Fin 10), S.card = 10 ∧ IsVertexCover T10 S from
    ⟨univ, by simp, fun u _ _ => Or.inl (mem_univ u)⟩⟩
  rintro _ ⟨S, rfl, hS⟩
  exact five_le_of_hits (a := ma) (b := mb) (by decide) (by decide) (by decide)
    fun i => hS (ma i) (mb i) (by revert i; decide)

/-- `fc9f0a3c` refuted: `T₁₀` satisfies `total_domination_number < matching_number` and is a tree. -/
theorem refutes_fc9f0a3c : totalDominationNumber T10 < matchingNumber T10 ∧ T10.IsTree :=
  ⟨by have := totalDomination_T10_le; have := matching_T10_ge; omega, T10_isTree⟩

/-- `7b070024` refuted: `T₁₀` satisfies `total_domination_number < vertex_cover_number` and is a tree. -/
theorem refutes_7b070024 : totalDominationNumber T10 < vertexCoverNumber T10 ∧ T10.IsTree :=
  ⟨by have := totalDomination_T10_le; have := vertexCover_T10_ge; omega, T10_isTree⟩

/-! ## Two more trees from the `n = 16, 17` sweeps (witness-only certificates)

* `6fceba93` : `(7/8)·roman_domination_number < matching_number ⇒ ¬tree`. `T₁₆` (graph6 `OpCGGQ?O??_@?@??_?G?O`)
  has `γ_R ≤ 9` and `ν ≥ 8` (in fact `γ_R = 9`, `ν = 8`): `63/8 < 8`.
* `cb9c78f3` : `(17/12)·two_rainbow_domination_number − 5/6 < annihilation_number ⇒ ¬tree`. `T₁₇` (graph6
  `PqD?I?@O??g??@O???I????C`, a spider with seven legs of length 2 at vertex 1 plus the pendant path `1-0-2`) has
  `γ_{r2} ≤ 9` and annihilation number `≥ 12` (both equalities): `17·9/12 − 5/6 = 143/12 < 12`.
-/

/-- GraphCalc `annihilation_number`: the largest `k` such that some `k` vertices have degree sum at most `|E|`
(equivalently, the `k` smallest degrees sum to at most `|E|`). -/
noncomputable def annihilationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup {k | ∃ S : Finset V, S.card = k ∧ ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card}

theorem le_annihilationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card) : S.card ≤ annihilationNumber G :=
  le_csSup ⟨Fintype.card V, fun _ ⟨N, hN, _⟩ => hN ▸ card_le_univ N⟩ ⟨S, rfl, hS⟩

def t16E : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 8), (1, 9), (2, 3), (3, 4), (4, 5), (4, 7), (5, 6), (9, 10), (10, 11), (10, 15), (11, 12),
   (12, 13), (13, 14)]

/-- `T₁₆`, graph6 `OpCGGQ?O??_@?@??_?G?O`. -/
abbrev T16 : SimpleGraph (Fin 16) := ofEdges 16 t16E

theorem T16_isTree : T16.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_of_parent T16 (by decide +kernel), ?_⟩
  have hs := sum_degrees_eq_twice_card_edges T16
  have hsum : ∑ v, T16.degree v = 30 := by decide +kernel
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  omega

/-- The Roman function with value `2` on `{0, 4, 10, 13}` and `1` on `{6}`: weight `9`. -/
def romanT16 (v : Fin 16) : ℕ := if v = 0 ∨ v = 4 ∨ v = 10 ∨ v = 13 then 2 else if v = 6 then 1 else 0

theorem roman_T16_le : romanNumber T16 ≤ 9 :=
  Nat.sInf_le ⟨romanT16, by unfold IsRDF; decide +kernel, by decide +kernel⟩

theorem matching_T16_ge : 8 ≤ matchingNumber T16 := by
  have h : IsMatching T16 {((0 : Fin 16), (8 : Fin 16)), (1, 9), (2, 3), (4, 7), (5, 6), (10, 15), (11, 12),
      (13, 14)} := by
    unfold IsMatching; decide +kernel
  have := le_matchingNumber T16 h
  rwa [show ({((0 : Fin 16), (8 : Fin 16)), (1, 9), (2, 3), (4, 7), (5, 6), (10, 15), (11, 12), (13, 14)} :
    Finset (Fin 16 × Fin 16)).card = 8 from by decide] at this

/-- `6fceba93` refuted: `T₁₆` satisfies `(7/8)·γ_R < ν` and is a tree. -/
theorem refutes_6fceba93 : (7 / 8 : ℚ) * romanNumber T16 < matchingNumber T16 ∧ T16.IsTree := by
  refine ⟨?_, T16_isTree⟩
  have h1 : (romanNumber T16 : ℚ) ≤ 9 := by exact_mod_cast roman_T16_le
  have h2 : (8 : ℚ) ≤ matchingNumber T16 := by exact_mod_cast matching_T16_ge
  linarith

def t17E : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 3), (1, 5), (1, 7), (1, 9), (1, 11), (1, 13), (1, 15), (3, 4), (5, 6), (7, 8), (9, 10),
   (11, 12), (13, 14), (15, 16)]

/-- `T₁₇`, graph6 `PqD?I?@O??g??@O???I????C`. -/
abbrev T17 : SimpleGraph (Fin 17) := ofEdges 17 t17E

theorem T17_isTree : T17.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_of_parent T17 (by decide +kernel), ?_⟩
  have hs := sum_degrees_eq_twice_card_edges T17
  have hsum : ∑ v, T17.degree v = 32 := by decide +kernel
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  omega

theorem T17_card_edges : T17.edgeFinset.card = 16 := by
  have hs := sum_degrees_eq_twice_card_edges T17
  have hsum : ∑ v, T17.degree v = 32 := by decide +kernel
  omega

/-- 2-rainbow function: colour `0` on vertex `1`, colour `1` on the eight leaves `2, 4, …, 16`; weight `9`. -/
def rbT17 (v : Fin 17) : Option (Fin 2) :=
  if v = 1 then some 0 else if v.val % 2 = 0 ∧ v ≠ 0 then some 1 else none

theorem rainbow_T17_le : rainbowNumber T17 2 ≤ 9 :=
  Nat.sInf_le ⟨rbT17, by unfold IsRainbow; decide +kernel, by decide +kernel⟩

/-- The eight leaves and the degree-2 vertices `0, 3, 5, 7` have degree sum `16 = |E|`. -/
theorem annihilation_T17_ge : 12 ≤ annihilationNumber T17 := by
  have h := le_annihilationNumber T17 (S := ({0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16} : Finset (Fin 17)))
    (by rw [T17_card_edges]; decide +kernel)
  rwa [show (({0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16} : Finset (Fin 17))).card = 12 from by decide] at h

/-- `cb9c78f3` refuted: `T₁₇` satisfies `(17/12)·γ_{r2} − 5/6 < annihilation_number` and is a tree. -/
theorem refutes_cb9c78f3 :
    (17 / 12 : ℚ) * rainbowNumber T17 2 + (-5 / 6) < annihilationNumber T17 ∧ T17.IsTree := by
  refine ⟨?_, T17_isTree⟩
  have h1 : (rainbowNumber T17 2 : ℚ) ≤ 9 := by exact_mod_cast rainbow_T17_le
  have h2 : (12 : ℚ) ≤ annihilationNumber T17 := by exact_mod_cast annihilation_T17_ge
  linarith

end LeanSpectral.SmallTreeRefutations
