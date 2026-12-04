import LeanSpectral.NarrowRefutations

/-!
# AutoGraphForge reverse implications `(inequality) ⇒ (class)`: five representative refutations

Found by `search/agf_degen/rev.py` (closed-form families `K_n`, `K_{a,b}`, `P_n`, `C_n`) and re-checked
independently by `verify_rev.py` (GraphCalc definitions, exhaustive search up to automorphism).
A conjecture `H ⇒ C` is refuted by a graph satisfying `H` but not `C`.

| id | conjecture | witness |
|---|---|---|
| `079a9fcc` | `87 ≤ size ⇒ ¬tree` | `P₈₈` (a tree with 87 edges) |
| `8e703e05` | `avg_deg < slater/17 + 16/17 ⇒ ¬connected` | `P₅₂`: `102/52 < 2`, `slater = 18` |
| `9d723793` | `Z < (14/13)·Z₂ - 1/13 ⇒ ¬connected` | `K₁₇`: `Z ≤ 16`, `Z₂ ≥ 15` |
| `6b0b46e9` | `Z_c < (13/12)·Δ - 7/6 ⇒ ¬tree` | `K₁,₁₅`: `Z_c ≤ 15`, `Δ = 15` |
| `5df4c760` | `4·δ < Z₂ ⇒ ¬eulerian` | `K₂,₁₂`: `δ = 2`, `Z₂ ≥ 9` |

GraphCalc: `size` = number of edges, `average_degree = 2m/n`, `maximum_degree`/`minimum_degree` = Mathlib's
`maxDegree`/`minDegree`, `slater` as in `BurningSlater.slater`, `connected_zero_forcing_number` = least zero forcing
set inducing a connected subgraph, `eulerian` = `GraphCalcDom.IsEulerian`.
-/

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace LeanSpectral.RevRefutations

open LeanSpectral.GraphCalcDom LeanSpectral.NarrowRefutations

section defs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def size : ℕ := G.edgeFinset.card

/-- GraphCalc `average_degree`. -/
def averageDegree : ℚ := (∑ v, G.degree v : ℕ) / Fintype.card V

noncomputable def connectedZeroForcingNumber : ℕ :=
  sInf {c | ∃ S : Finset V, S.card = c ∧ (G.induce (S : Set V)).Connected ∧
    ∃ t, (forceStep G 1)^[t] S = univ}

end defs

/-- `K_{a,b}` is connected when both parts are nonempty. -/
theorem cbg_connected {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (cbg a b).Connected := by
  have h0 : ∀ i : Fin (a + b), (cbg a b).Reachable i ⟨0, by omega⟩ := by
    intro i
    by_cases hi : i.val < a
    · by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
      · have h1 : (cbg a b).Adj i ⟨a, by omega⟩ := cbg_adj.2 (by simp; omega)
        have h2 : (cbg a b).Adj ⟨a, by omega⟩ ⟨0, by omega⟩ := cbg_adj.2 (by simp; omega)
        exact h1.reachable.trans h2.reachable
    · exact (cbg_adj.2 (by simp; omega) : (cbg a b).Adj i ⟨0, by omega⟩).reachable
  have : Nonempty (Fin (a + b)) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun i j => (h0 i).trans (h0 j).symm⟩

/-! ## `079a9fcc` on `P₈₈`: `87 ≤ size ⇒ ¬tree` -/

theorem size_P88 : size (pathGraph 88) = 87 := by
  have := (isTree_pathGraph_add_one 87).card_edgeFinset
  rw [Fintype.card_fin] at this
  unfold size
  have h : (pathGraph 88).edgeFinset.card + 1 = 88 := by convert this
  omega

/-- `079a9fcc` refuted: `P₈₈` satisfies `87 ≤ size` and is a tree. -/
theorem refutes_079a9fcc : 87 ≤ size (pathGraph 88) ∧ (pathGraph 88).IsTree :=
  ⟨size_P88.ge, isTree_pathGraph_add_one 87⟩

/-! ## `8e703e05` on `P₅₂`: `average_degree < slater/17 + 16/17 ⇒ ¬connected` -/

theorem avgdeg_P52 : averageDegree (pathGraph 52) = 102 / 52 := by
  have ht := (isTree_pathGraph_add_one 51).card_edgeFinset
  have hs := sum_degrees_eq_twice_card_edges (pathGraph 52)
  rw [Fintype.card_fin] at ht
  unfold averageDegree
  rw [hs, Fintype.card_fin]
  have : (pathGraph 52).edgeFinset.card = 51 := by
    have h : (pathGraph 52).edgeFinset.card + 1 = 52 := by convert ht
    omega
  rw [this]; norm_num

theorem slater_P52_ge : 18 ≤ BurningSlater.slater (pathGraph 52) := by
  have hdeg : ∀ v : Fin 52, (pathGraph 52).degree v ≤ 2 := by decide +kernel
  refine le_csInf ⟨52, univ, card_univ.trans (Fintype.card_fin _), by simp⟩ fun k ⟨S, hk, h⟩ => ?_
  have : ∑ v ∈ S, (pathGraph 52).degree v ≤ ∑ _v ∈ S, 2 := sum_le_sum fun v _ => hdeg v
  rw [sum_const, smul_eq_mul, Fintype.card_fin] at *
  omega

/-- `8e703e05` refuted: `P₅₂` satisfies `average_degree < slater/17 + 16/17` and is connected. -/
theorem refutes_8e703e05 :
    averageDegree (pathGraph 52) < (1 / 17 : ℚ) * BurningSlater.slater (pathGraph 52) + 16 / 17 ∧
      (pathGraph 52).Connected := by
  refine ⟨?_, connected_pathGraph_add_one 51⟩
  rw [avgdeg_P52]
  have : (18 : ℚ) ≤ BurningSlater.slater (pathGraph 52) := by exact_mod_cast slater_P52_ge
  linarith

/-! ## `9d723793` on `K₁₇`: `Z < (14/13)·Z₂ - 1/13 ⇒ ¬connected` -/

abbrev K17 : SimpleGraph (Fin 17) := ⊤

theorem zf_K17_le : kForcingNumber K17 1 ≤ 16 := by
  have hc : (univ.filter fun v : Fin 17 => v ≠ 0).card = 16 := by decide +kernel
  have ht : (forceStep K17 1)^[1] (univ.filter fun v : Fin 17 => v ≠ 0) = univ := by decide +kernel
  exact Nat.sInf_le ⟨_, hc, 1, ht⟩

/-- Every blue set of at most `14` vertices of `K₁₇` is closed under 2-forcing (≥ 3 white vertices,
all adjacent to every blue vertex). -/
theorem zf2_K17_ge : 15 ≤ kForcingNumber K17 2 := by
  refine le_csInf ⟨17, univ, by simp, 0, rfl⟩ fun c ⟨S, hc, t, ht⟩ => ?_
  by_contra hlt
  have hclosed : forceStep K17 2 S ⊆ S := by
    intro w hw
    simp only [forceStep, mem_union, mem_filter, mem_univ, true_and] at hw
    rcases hw with hw | ⟨v, hvS, _, hcard⟩
    · exact hw
    exfalso
    have hsub : univ.filter (· ∉ S) ⊆ whiteNbrs K17 S v := by
      intro x hx
      rw [mem_filter] at hx
      simp only [whiteNbrs, mem_filter, mem_neighborFinset, top_adj]
      exact ⟨fun h => hx.2 (h ▸ hvS), hx.2⟩
    have h1 := card_le_card hsub
    have he : univ.filter (· ∉ S) = Sᶜ := by ext; simp
    rw [he, card_compl, Fintype.card_fin] at h1
    omega
  have hsub := iterate_subset_of_closed 2 (subset_refl S) hclosed t
  rw [ht] at hsub
  have := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at this
  omega

/-- `9d723793` refuted: `K₁₇` satisfies `Z < (14/13)·Z₂ - 1/13` and is connected. -/
theorem refutes_9d723793 :
    (kForcingNumber K17 1 : ℚ) < 14 / 13 * kForcingNumber K17 2 - 1 / 13 ∧ K17.Connected := by
  refine ⟨?_, connected_top⟩
  have h1 : (kForcingNumber K17 1 : ℚ) ≤ 16 := by exact_mod_cast zf_K17_le
  have h2 : (15 : ℚ) ≤ kForcingNumber K17 2 := by exact_mod_cast zf2_K17_ge
  linarith

/-! ## `6b0b46e9` on the star `K₁,₁₅`: `Z_c < (13/12)·Δ - 7/6 ⇒ ¬tree` -/

abbrev K115 : SimpleGraph (Fin 16) := cbg 1 15

/-- Witness: centre and leaves `1, …, 14` (connected; the centre forces leaf `15`). -/
def Zc : Finset (Fin 16) := univ.filter fun v => v ≠ 15

theorem czf_star_le : connectedZeroForcingNumber K115 ≤ 15 := by
  have hc : Zc.card = 15 := by decide +kernel
  have ht : (forceStep K115 1)^[1] Zc = univ := by decide +kernel
  have h0 : (0 : Fin 16) ∈ Zc := by decide +kernel
  have hconn : (K115.induce (Zc : Set (Fin 16))).Connected := by
    have : Nonempty (Zc : Set (Fin 16)) := ⟨⟨0, h0⟩⟩
    have hr : ∀ x : (Zc : Set (Fin 16)), (K115.induce (Zc : Set (Fin 16))).Reachable x ⟨0, h0⟩ := by
      intro x
      by_cases hx : x.1 = 0
      · rw [show x = ⟨0, h0⟩ from Subtype.ext hx]
      · apply Adj.reachable
        show K115.Adj x.1 0
        rw [cbg_adj]
        have : x.1.val ≠ 0 := fun h => hx (Fin.ext h)
        simp; omega
    exact ⟨fun x y => (hr x).trans (hr y).symm⟩
  exact Nat.sInf_le ⟨Zc, hc, hconn, 1, ht⟩

theorem maxDegree_star : K115.maxDegree = 15 := by
  apply le_antisymm
  · exact maxDegree_le_of_forall_degree_le K115 15 (by decide +kernel)
  · have : K115.degree 0 = 15 := by decide +kernel
    exact this.symm.le.trans (degree_le_maxDegree _ 0)

theorem star_isTree : K115.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨cbg_connected (by norm_num) (by norm_num), ?_⟩
  have hs := sum_degrees_eq_twice_card_edges K115
  have hsum : ∑ v, K115.degree v = 30 := by decide +kernel
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  omega

/-- `6b0b46e9` refuted: `K₁,₁₅` satisfies `Z_c < (13/12)·Δ - 7/6` and is a tree. -/
theorem refutes_6b0b46e9 :
    (connectedZeroForcingNumber K115 : ℚ) < 13 / 12 * K115.maxDegree - 7 / 6 ∧ K115.IsTree := by
  refine ⟨?_, star_isTree⟩
  rw [maxDegree_star]
  have : (connectedZeroForcingNumber K115 : ℚ) ≤ 15 := by exact_mod_cast czf_star_le
  push_cast
  linarith

/-! ## `5df4c760` on `K₂,₁₂`: `4·δ < Z₂ ⇒ ¬eulerian` -/

abbrev K212 : SimpleGraph (Fin 14) := cbg 2 12

/-- **`Z₂(K₂,₁₂) ≥ 9`**: from at most `8` blue vertices, `T = S ∪ A` (`A = {0, 1}`) is closed: the white
vertices all lie in `B`, there are at least `4` of them, and they are exactly the white neighbours of
any blue vertex of `A`; blue vertices of `B` have no white neighbour. -/
theorem zf2_K212_ge : 9 ≤ kForcingNumber K212 2 := by
  refine le_csInf ⟨14, univ, by simp, 0, rfl⟩ fun c ⟨S, hc, t, ht⟩ => ?_
  by_contra hlt
  set T := S ∪ univ.filter (fun v : Fin 14 => v.val < 2) with hT
  have hA : (univ.filter fun v : Fin 14 => v.val < 2).card = 2 := by decide +kernel
  have hTc : T.card ≤ 10 := (card_union_le _ _).trans (by omega)
  have hclosed : forceStep K212 2 T ⊆ T := by
    intro w hw
    simp only [forceStep, mem_union, mem_filter, mem_univ, true_and] at hw
    rcases hw with hw | ⟨v, hvT, hvw, hcard⟩
    · exact hw
    by_contra hwT
    have hw2 : ¬ w.val < 2 := fun h => hwT (mem_union_right _ (by simp; omega))
    have hv2 : v.val < 2 := (cbg_adj.1 hvw).2 hw2
    have hsub : univ.filter (· ∉ T) ⊆ whiteNbrs K212 T v := by
      intro x hx
      rw [mem_filter] at hx
      have hx2 : ¬ x.val < 2 := fun h => hx.2 (mem_union_right _ (by simp; omega))
      simp only [whiteNbrs, mem_filter, mem_neighborFinset, cbg_adj]
      exact ⟨⟨fun _ => hx2, fun _ => hv2⟩, hx.2⟩
    have h1 := card_le_card hsub
    have he : univ.filter (· ∉ T) = Tᶜ := by ext; simp
    rw [he, card_compl, Fintype.card_fin] at h1
    omega
  have hsub := iterate_subset_of_closed 2 (subset_union_left (s₂ := univ.filter fun v : Fin 14 => v.val < 2))
    hclosed t
  rw [ht] at hsub
  have := card_le_card hsub
  rw [card_univ, Fintype.card_fin, ← hT] at this
  omega

theorem minDegree_K212_le : K212.minDegree ≤ 2 := by
  have : K212.degree 2 = 2 := by decide +kernel
  exact (minDegree_le_degree _ 2).trans this.le

theorem K212_eulerian : IsEulerian K212 := by
  refine ⟨cbg_connected (by norm_num) (by norm_num), fun v => ?_⟩
  have h : ∀ v : Fin 14, K212.degree v % 2 = 0 := by decide +kernel
  exact Nat.even_iff.2 (h v)

/-- `5df4c760` refuted: `K₂,₁₂` satisfies `4·δ < Z₂` and is eulerian. -/
theorem refutes_5df4c760 : 4 * K212.minDegree < kForcingNumber K212 2 ∧ IsEulerian K212 := by
  refine ⟨?_, K212_eulerian⟩
  have := minDegree_K212_le
  have := zf2_K212_ge
  omega

end LeanSpectral.RevRefutations
