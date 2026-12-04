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

end LeanSpectral.SmallTreeRefutations
