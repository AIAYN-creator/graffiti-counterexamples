import LeanSpectral.SmallTreeRefutations

/-!
# A reverse implication `(inequality) ⇒ ¬cubic` refuted by a connected cubic graph on 14 vertices

Found by the exhaustive sweep of all 509 connected cubic graphs on 14 vertices (`agf_degen/gen_cubic.py`, counts
checked against OEIS A002851; `agf_degen/sweep_small.py`). It was then re-checked independently with the
brute-force GraphCalc definitions (`agf_degen/verify_small.py`).

Witness `Q₁₄` (graph6 `MB@I@CG_kAE@_GB?_`), edges
`0-9 0-10 0-12 1-3 1-5 1-6 2-3 2-7 2-11 3-11 4-5 4-8 4-13 5-13 6-7 6-9 7-10 8-9 8-12 10-11 12-13`.

* `2de9139e` : `power_domination_number < residue/4 + 1/4 ⇒ ¬cubic`.
  `Q₁₄` is cubic, has power domination number `1` (the vertex `2`: `N[2]` zero-forces everything in 5 rounds),
  and its residue is `4`, so `1 < 4/4 + 1/4`.
-/

open Finset SimpleGraph

namespace LeanSpectral.SmallCubicRefutations

open LeanSpectral.GraphCalcDom LeanSpectral.NarrowRefutations LeanSpectral.SmallTreeRefutations

section defs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- GraphCalc `power_domination_number`: the least size of a nonempty `S` such that `N[S]`
zero-forces the whole graph. -/
noncomputable def powerDominationNumber : ℕ :=
  sInf {c | ∃ S : Finset V, S.card = c ∧ S.Nonempty ∧
    ∃ t, (forceStep G 1)^[t] (S ∪ S.biUnion fun v => G.neighborFinset v) = univ}

end defs

def qE : List (ℕ × ℕ) :=
  [(0, 9), (0, 10), (0, 12), (1, 3), (1, 5), (1, 6), (2, 3), (2, 7), (2, 11), (3, 11), (4, 5), (4, 8), (4, 13),
   (5, 13), (6, 7), (6, 9), (7, 10), (8, 9), (8, 12), (10, 11), (12, 13)]

/-- `Q₁₄`, graph6 `MB@I@CG_kAE@_GB?_`. -/
abbrev Q14 : SimpleGraph (Fin 14) := ofEdges 14 qE

theorem Q14_cubic : Q14.IsRegularOfDegree 3 := by
  intro v; revert v; decide +kernel

theorem Q14_powerDomination_le : powerDominationNumber Q14 ≤ 1 :=
  Nat.sInf_le ⟨{2}, rfl, singleton_nonempty _, 5, by decide +kernel⟩

theorem degreeSeq_Q14 : degreeSeq Q14 = List.replicate 14 3 := by
  unfold degreeSeq
  rw [List.eq_replicate_iff]
  refine ⟨by rw [Multiset.length_sort]; simp, fun b hb => ?_⟩
  rw [Multiset.mem_sort, Multiset.mem_map] at hb
  obtain ⟨x, -, rfl⟩ := hb
  convert Q14_cubic x using 1

theorem residue_Q14 : residue Q14 = 4 := by
  unfold residue
  rw [degreeSeq_Q14, Fintype.card_fin]
  decide +kernel

/-- `2de9139e` refuted: `Q₁₄` satisfies `power_domination_number < residue/4 + 1/4` and is cubic. -/
theorem refutes_2de9139e :
    (powerDominationNumber Q14 : ℚ) < 1 / 4 * residue Q14 + 1 / 4 ∧ Q14.IsRegularOfDegree 3 := by
  refine ⟨?_, Q14_cubic⟩
  rw [residue_Q14]
  have : (powerDominationNumber Q14 : ℚ) ≤ 1 := by exact_mod_cast Q14_powerDomination_le
  push_cast
  linarith

end LeanSpectral.SmallCubicRefutations
