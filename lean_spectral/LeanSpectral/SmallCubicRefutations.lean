import LeanSpectral.SmallTreeRefutations
import LeanSpectral.BurningSlater
import Mathlib.Combinatorics.SimpleGraph.Diam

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
  LeanSpectral.BurningSlater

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

/-! ## A cubic graph of diameter `9` on 16 vertices (sweep of all 4060 connected cubic graphs, `n = 16`)

Witness `L₁₆` (graph6 `O@AH?eAGY?G@a?B?i???X`): a cubic "chain" with `diam = 9` (`d(4, 10) = 9`).
* `06ee9410` : `domination_number < (2/5)·diameter + 3/5 ⇒ ¬cubic`. `γ(L₁₆) ≤ 4` via `{3, 4, 8, 10}`, and
  `4 < 2/5·9 + 3/5 = 21/5`.
* `9d5bcca6` : `slater < (2/5)·diameter + 3/5 ⇒ ¬cubic`. Any `4` vertices give `4 + 4·3 ≥ 16`, so `sl(L₁₆) ≤ 4`.
The lower bound `diam ≥ 9` comes from a BFS potential (`le_dist_of_potential`); connectivity from a BFS
spanning tree (`connected_of_rank`).
-/

section tools
variable {V : Type*} (G : SimpleGraph V)

/-- Connectivity from a rooted spanning tree given by a parent map that decreases a rank. -/
theorem connected_of_rank [Nonempty V] (root : V) (par : V → V) (rank : V → ℕ)
    (h : ∀ v, v ≠ root → G.Adj (par v) v ∧ rank (par v) < rank v) : G.Connected := by
  have key : ∀ k, ∀ v, rank v = k → G.Reachable root v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      by_cases h0 : v = root
      · subst h0; exact Reachable.refl _
      · obtain ⟨hadj, hlt⟩ := h v h0
        exact (ih _ (hv ▸ hlt) _ rfl).trans hadj.reachable
  exact ⟨fun u v => (key _ u rfl).symm.trans (key _ v rfl)⟩

/-- A potential that grows by at most `1` along edges and vanishes at `u` bounds `d(u, ·)` from below. -/
theorem le_dist_of_potential (hconn : G.Connected) (f : V → ℕ) (u v : V) (hu : f u = 0)
    (hf : ∀ x y, G.Adj x y → f y ≤ f x + 1) : f v ≤ G.dist u v := by
  have walk : ∀ {x y} (p : G.Walk x y), f y ≤ f x + p.length := by
    intro x y p
    induction p with
    | nil => simp
    | cons h p ih => have := hf _ _ h; simp only [Walk.length_cons]; omega
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have := walk p; omega

end tools

section domdef
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- GraphCalc `domination_number`. -/
noncomputable def dominationNumber : ℕ := sInf {k | ∃ S : Finset V, S.card = k ∧ IsDominating G S}

end domdef

def lE : List (ℕ × ℕ) :=
  [(0, 5), (0, 8), (0, 12), (1, 10), (1, 11), (1, 14), (2, 3), (2, 6), (2, 9), (3, 7), (3, 14), (4, 5), (4, 12),
   (4, 13), (5, 13), (6, 7), (6, 8), (7, 9), (8, 9), (10, 11), (10, 15), (11, 15), (12, 13), (14, 15)]

/-- `L₁₆`, graph6 `O@AH?eAGY?G@a?B?i???X`. -/
abbrev L16 : SimpleGraph (Fin 16) := ofEdges 16 lE

/-- BFS distances from vertex `4`. -/
def bfsL (v : Fin 16) : ℕ :=
  [2, 8, 5, 6, 0, 1, 4, 5, 3, 4, 9, 9, 1, 1, 7, 8].getD v.val 0

/-- BFS parents (towards `4`). -/
def parL (v : Fin 16) : Fin 16 :=
  [5, 14, 6, 2, 4, 4, 8, 6, 0, 8, 1, 1, 4, 4, 3, 14].getD v.val 0

theorem L16_cubic : L16.IsRegularOfDegree 3 := by
  intro v; revert v; decide +kernel

theorem L16_connected : L16.Connected :=
  connected_of_rank L16 4 parL bfsL (by decide +kernel)

theorem L16_diam_ge : 9 ≤ L16.diam := by
  have h := le_dist_of_potential L16 L16_connected bfsL 4 10 rfl (by decide +kernel)
  exact h.trans (dist_le_diam (connected_iff_ediam_ne_top.1 L16_connected))

theorem L16_domination_le : dominationNumber L16 ≤ 4 :=
  Nat.sInf_le ⟨{3, 4, 8, 10}, by decide, by unfold IsDominating; decide +kernel⟩

theorem L16_slater_le : slater L16 ≤ 4 :=
  Nat.sInf_le ⟨{0, 1, 2, 3}, by decide, by decide +kernel⟩

/-- `06ee9410` refuted: `L₁₆` satisfies `γ < (2/5)·diam + 3/5` and is cubic. -/
theorem refutes_06ee9410 :
    (dominationNumber L16 : ℚ) < 2 / 5 * L16.diam + 3 / 5 ∧ L16.IsRegularOfDegree 3 := by
  refine ⟨?_, L16_cubic⟩
  have h1 : (dominationNumber L16 : ℚ) ≤ 4 := by exact_mod_cast L16_domination_le
  have h2 : (9 : ℚ) ≤ L16.diam := by exact_mod_cast L16_diam_ge
  linarith

/-- `9d5bcca6` refuted: `L₁₆` satisfies `slater < (2/5)·diam + 3/5` and is cubic. -/
theorem refutes_9d5bcca6 : (slater L16 : ℚ) < 2 / 5 * L16.diam + 3 / 5 ∧ L16.IsRegularOfDegree 3 := by
  refine ⟨?_, L16_cubic⟩
  have h1 : (slater L16 : ℚ) ≤ 4 := by exact_mod_cast L16_slater_le
  have h2 : (9 : ℚ) ≤ L16.diam := by exact_mod_cast L16_diam_ge
  linarith

end LeanSpectral.SmallCubicRefutations
