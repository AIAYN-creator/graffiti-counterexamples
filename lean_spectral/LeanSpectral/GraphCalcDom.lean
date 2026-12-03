import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic
import LeanSpectral.BurningSlater

/-!
# AutoGraphForge refutations: rook graphs, `P₁₈`, `C₅₉`

GraphCalc definitions (RandyRDavila/GraphCalc, `domination.py`, `degree.py`, `classics.py`):
* double Roman: `f : V → {0,1,2,3}`; `f v = 0` ⇒ a neighbour with `3` or two neighbours with `2`;
  `f v = 1` ⇒ a neighbour with value `≥ 2`. Roman: `f v = 0` ⇒ a neighbour with `2`.
* outer-connected domination: `S` dominating and `G[V ∖ S]` connected (in particular nonempty).
* restrained domination: `S` dominating and every `v ∉ S` has a neighbour `∉ S`.
* triameter: max over 3-element vertex sets of `d(u,v) + d(v,w) + d(u,w)` (`0` if `n < 3`).
* residue: Havel–Hakimi on the decreasingly sorted degree sequence, number of zeros left.
* burning number: `LeanSpectral.BurningSlater.burningNumber` (covering form = GraphCalc's MIP).

Results:
* `doubleRomanNumber_rook : γ_dR(K_n □ K_n) = 2n` (row/column argument), `triameter (K_n □ K_n) = 6`
  for `n ≥ 3`, `residue (K₁₃ □ K₁₃) = 7`;
  `refute_2da0fe6a`, `refute_227806e7`.
* `outerConnected_P18 : γ_oc(P₁₈) = 16`, `γ_R(P₁₈) ≤ 12`, `γ_dR(P₁₈) ≤ 18`;
  `refute_b2dcf079`, `refute_4df337b2`.
* `restrained_C59 : γ_r(C₅₉) = 21`, `burning(C₅₉) ≤ 8`; `refute_45c400af`.
* Class membership (`IsNontrivial`, `IsClawFree`, `IsTree`, `IsEulerian`, `IsSubcubic`) and the
  bundled statements `refutes_*` (hypotheses `∧` failed conclusion) for all five conjectures.
-/

open Finset SimpleGraph

namespace LeanSpectral.GraphCalcDom

/-! ## Havel–Hakimi (GraphCalc `residue`) -/

/-- Insert into a decreasingly sorted list. -/
def insDesc (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if b ≤ a then a :: b :: l else b :: insDesc a l

/-- Insertion sort, decreasing. -/
def sortDesc : List ℕ → List ℕ
  | [] => []
  | a :: l => insDesc a (sortDesc l)

/-- One Havel–Hakimi step: pop the head `d`, subtract one from the next `d` entries, re-sort. -/
def hhStep : List ℕ → List ℕ
  | [] => []
  | d :: ds => sortDesc ((ds.take d).map (· - 1) ++ ds.drop d)

/-- Repeat while the head is positive (`fuel` bounds the number of steps); return the length. -/
def hhAux : ℕ → List ℕ → ℕ
  | 0, l => l.length
  | _ + 1, [] => 0
  | fuel + 1, d :: ds => if d = 0 then ds.length + 1 else hhAux fuel (hhStep (d :: ds))

/-! ## GraphCalc invariants -/

section defs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Double Roman dominating function (GraphCalc). -/
def IsDRDF (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 3) ∧
  (∀ v, f v = 0 → (∃ u, G.Adj v u ∧ f u = 3) ∨
      ∃ u w, u ≠ w ∧ G.Adj v u ∧ G.Adj v w ∧ f u = 2 ∧ f w = 2) ∧
  (∀ v, f v = 1 → ∃ u, G.Adj v u ∧ 2 ≤ f u)

noncomputable def doubleRomanNumber : ℕ :=
  sInf {w | ∃ f : V → ℕ, IsDRDF G f ∧ ∑ v, f v = w}

/-- Roman dominating function. -/
def IsRDF (f : V → ℕ) : Prop := (∀ v, f v ≤ 2) ∧ ∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 2

noncomputable def romanNumber : ℕ := sInf {w | ∃ f : V → ℕ, IsRDF G f ∧ ∑ v, f v = w}

def IsDominating (S : Finset V) : Prop := ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

noncomputable def outerConnectedNumber : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsDominating G S ∧ (G.induce {v | v ∉ S}).Connected}

noncomputable def restrainedNumber : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsDominating G S ∧
    ∀ v, v ∉ S → ∃ u, u ∉ S ∧ G.Adj v u}

noncomputable def triameter : ℕ :=
  (univ.filter fun t : V × V × V => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2).sup
    fun t => G.dist t.1 t.2.1 + G.dist t.2.1 t.2.2 + G.dist t.1 t.2.2

/-- Degree sequence, sorted decreasingly. -/
def degreeSeq : List ℕ := (univ.val.map fun v => G.degree v).sort (· ≥ ·)

def residue : ℕ := hhAux (Fintype.card V) (degreeSeq G)

end defs

/-! ## Rook graphs `K_n □ K_n` -/

section rook

abbrev rook (n : ℕ) : SimpleGraph (Fin n × Fin n) := (⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin n))

instance (n : ℕ) : DecidableRel (rook n).Adj := fun _ _ => decidable_of_iff _ boxProd_adj.symm

theorem rook_adj {n : ℕ} {x y : Fin n × Fin n} :
    (rook n).Adj x y ↔ (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1) := by
  simp [rook, boxProd_adj]

/-- Upper witness: `2` on the diagonal (a permutation), `0` elsewhere. -/
def diagF (n : ℕ) (x : Fin n × Fin n) : ℕ := if x.1 = x.2 then 2 else 0

theorem diagF_isDRDF (n : ℕ) : IsDRDF (rook n) (diagF n) := by
  refine ⟨fun x => by unfold diagF; split_ifs <;> omega, fun x hx => Or.inr ?_, fun x hx => ?_⟩
  · have hne : x.1 ≠ x.2 := by intro h; simp [diagF, h] at hx
    refine ⟨(x.1, x.1), (x.2, x.2), fun h => hne (congrArg Prod.fst h), ?_, ?_,
      by simp [diagF], by simp [diagF]⟩
    · exact rook_adj.2 (Or.inr ⟨fun h => hne h.symm, rfl⟩)
    · exact rook_adj.2 (Or.inl ⟨hne, rfl⟩)
  · exfalso; unfold diagF at hx; split_ifs at hx; omega

theorem diagF_weight (n : ℕ) : ∑ x, diagF n x = 2 * n := by
  rw [Fintype.sum_prod_type]
  simp only [diagF, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Row/column lemma.** Every double Roman dominating function of `K_n □ K_n` has weight `≥ 2n`:
either every row contains a value `≥ 2`, or some row has all values `≤ 1`, and then every column
carries weight `≥ 3`. -/
theorem two_mul_le_weight {n : ℕ} {f : Fin n × Fin n → ℕ} (hf : IsDRDF (rook n) f) :
    2 * n ≤ ∑ x, f x := by
  obtain ⟨-, h0, h1⟩ := hf
  rw [Fintype.sum_prod_type]
  by_cases hrow : ∀ i, ∃ j, 2 ≤ f (i, j)
  · calc 2 * n = ∑ _i : Fin n, 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ i, ∑ j, f (i, j) := Finset.sum_le_sum fun i _ => by
          obtain ⟨j, hj⟩ := hrow i
          exact hj.trans (Finset.single_le_sum (f := fun j => f (i, j))
            (fun _ _ => Nat.zero_le _) (mem_univ j))
  · push Not at hrow
    obtain ⟨i0, hi0⟩ := hrow
    -- a neighbour of `(i0, j)` with value `≥ 2` lies in column `j`
    have col : ∀ j u, (rook n).Adj (i0, j) u → 2 ≤ f u → u.2 = j ∧ u.1 ≠ i0 := by
      intro j u hu h2
      rcases rook_adj.1 hu with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨hb.symm, fun h => ha h.symm⟩
      · exfalso
        have := hi0 u.2
        rw [show ((i0, u.2) : Fin n × Fin n) = u from Prod.ext hb rfl] at this
        omega
    have colsum : ∀ j, 3 ≤ ∑ i, f (i, j) := by
      intro j
      have hcases : f (i0, j) = 0 ∨ f (i0, j) = 1 := by have := hi0 j; omega
      rcases hcases with hz | ho
      · rcases h0 _ hz with ⟨u, hu, h3⟩ | ⟨u, w, huw, hu, hw, hu2, hw2⟩
        · obtain ⟨hcol, -⟩ := col j u hu (by omega)
          have hfu : f (u.1, j) = 3 := by rw [← hcol]; exact h3
          calc 3 = f (u.1, j) := hfu.symm
            _ ≤ ∑ i, f (i, j) := Finset.single_le_sum (f := fun i => f (i, j))
                (fun _ _ => Nat.zero_le _) (mem_univ _)
        · obtain ⟨hcu, -⟩ := col j u hu (by omega)
          obtain ⟨hcw, -⟩ := col j w hw (by omega)
          have hne : u.1 ≠ w.1 := fun h => huw (Prod.ext h (hcu.trans hcw.symm))
          have hfu : f (u.1, j) = 2 := by rw [← hcu]; exact hu2
          have hfw : f (w.1, j) = 2 := by rw [← hcw]; exact hw2
          calc 3 ≤ f (u.1, j) + f (w.1, j) := by omega
            _ = ∑ i ∈ {u.1, w.1}, f (i, j) := (Finset.sum_pair (f := fun i => f (i, j)) hne).symm
            _ ≤ ∑ i, f (i, j) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      · obtain ⟨u, hu, h2⟩ := h1 _ ho
        obtain ⟨hcu, hne⟩ := col j u hu h2
        have hfu : 2 ≤ f (u.1, j) := by rw [← hcu]; exact h2
        calc 3 ≤ f (i0, j) + f (u.1, j) := by omega
          _ = ∑ i ∈ {i0, u.1}, f (i, j) := (Finset.sum_pair (f := fun i => f (i, j)) (Ne.symm hne)).symm
          _ ≤ ∑ i, f (i, j) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_comm]
    calc 2 * n ≤ ∑ _j : Fin n, 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
      _ ≤ ∑ j, ∑ i, f (i, j) := Finset.sum_le_sum fun j _ => colsum j

/-- **`γ_dR(K_n □ K_n) = 2n`.** -/
theorem doubleRomanNumber_rook (n : ℕ) : doubleRomanNumber (rook n) = 2 * n := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨diagF n, diagF_isDRDF n, diagF_weight n⟩
  · exact le_csInf ⟨_, diagF n, diagF_isDRDF n, rfl⟩ fun w ⟨f, hf, hw⟩ => hw ▸ two_mul_le_weight hf

theorem rook_walk2 {n : ℕ} {x y : Fin n × Fin n} (h1 : x.1 ≠ y.1) (h2 : x.2 ≠ y.2) :
    ∃ p : (rook n).Walk x y, p.length = 2 :=
  ⟨Walk.cons (rook_adj.2 (Or.inr ⟨h2, rfl⟩) : (rook n).Adj x (x.1, y.2))
    (Walk.cons (rook_adj.2 (Or.inl ⟨h1, rfl⟩) : (rook n).Adj (x.1, y.2) y) Walk.nil), rfl⟩

theorem rook_dist_le {n : ℕ} (x y : Fin n × Fin n) : (rook n).dist x y ≤ 2 := by
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2 = y.2
    · have : x = y := Prod.ext h1 h2
      subst this; simp
    · exact (dist_le (rook_adj.2 (Or.inr ⟨h2, h1⟩)).toWalk).trans (by simp)
  · by_cases h2 : x.2 = y.2
    · exact (dist_le (rook_adj.2 (Or.inl ⟨h1, h2⟩)).toWalk).trans (by simp)
    · obtain ⟨p, hp⟩ := rook_walk2 h1 h2
      exact (dist_le p).trans hp.le

theorem rook_dist_two {n : ℕ} {x y : Fin n × Fin n} (h1 : x.1 ≠ y.1) (h2 : x.2 ≠ y.2) :
    (rook n).dist x y = 2 := by
  have hle := rook_dist_le x y
  obtain ⟨p, -⟩ := rook_walk2 h1 h2
  have h0 : (rook n).dist x y ≠ 0 := fun h => by
    rcases dist_eq_zero_iff_eq_or_not_reachable.1 h with h | h
    · exact h1 (congrArg Prod.fst h)
    · exact h ⟨p⟩
  have h1' : (rook n).dist x y ≠ 1 := fun h => by
    rcases rook_adj.1 (dist_eq_one_iff_adj.1 h) with ⟨-, h⟩ | ⟨-, h⟩
    · exact h2 h
    · exact h1 h
  omega

/-- **`triameter (K_n □ K_n) = 6`** for `n ≥ 3`. -/
theorem triameter_rook {n : ℕ} (hn : 3 ≤ n) : triameter (rook n) = 6 := by
  unfold triameter
  apply le_antisymm
  · refine Finset.sup_le fun t _ => ?_
    have := rook_dist_le t.1 t.2.1
    have := rook_dist_le t.2.1 t.2.2
    have := rook_dist_le t.1 t.2.2
    omega
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let c : Fin n := ⟨2, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
    have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
    have hmem : ((a, a), (b, b), (c, c)) ∈ (univ.filter fun t : (Fin n × Fin n) × (Fin n × Fin n) ×
        (Fin n × Fin n) => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) := by
      simp [hab, hbc, hac]
    have := Finset.le_sup (f := fun t : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) =>
      (rook n).dist t.1 t.2.1 + (rook n).dist t.2.1 t.2.2 + (rook n).dist t.1 t.2.2) hmem
    rw [rook_dist_two (x := (a, a)) (y := (b, b)) hab hab, rook_dist_two (x := (b, b)) (y := (c, c)) hbc hbc,
      rook_dist_two (x := (a, a)) (y := (c, c)) hac hac] at this
    omega

theorem rook_degree (n : ℕ) (x : Fin n × Fin n) : (rook n).degree x = 2 * (n - 1) := by
  have h := degree_boxProd (G := (⊤ : SimpleGraph (Fin n))) (H := (⊤ : SimpleGraph (Fin n))) x
  convert h using 1
  have e := fun v => complete_graph_degree (V := Fin n) v
  simp only [completeGraph_eq_top, Fintype.card_fin] at e
  rw [e, e]
  omega

theorem degreeSeq_rook13 : degreeSeq (rook 13) = List.replicate 169 24 := by
  unfold degreeSeq
  rw [List.eq_replicate_iff]
  refine ⟨by rw [Multiset.length_sort]; simp, fun b hb => ?_⟩
  rw [Multiset.mem_sort, Multiset.mem_map] at hb
  obtain ⟨x, -, rfl⟩ := hb
  convert rook_degree 13 x using 1
  exact congrArg _ (Subsingleton.elim _ _)

/-- **`residue (K₁₃ □ K₁₃) = 7`** (Havel–Hakimi evaluated in the kernel). -/
theorem residue_rook13 : residue (rook 13) = 7 := by
  unfold residue
  rw [degreeSeq_rook13, show Fintype.card (Fin 13 × Fin 13) = 169 by simp]
  decide +kernel

/-- **`2da0fe6a` refuted**: `γ_dR(K₁₀ □ K₁₀) = 20 > 18.75 = (21/8)·triameter + 3`. -/
theorem refute_2da0fe6a :
    (21 / 8 : ℚ) * triameter (rook 10) + 3 < doubleRomanNumber (rook 10) := by
  rw [triameter_rook (by norm_num), doubleRomanNumber_rook]; norm_num

/-- **`227806e7` refuted**: `γ_dR(K₁₃ □ K₁₃) = 26 > 25.25 = (13/4)·residue + 5/2`. -/
theorem refute_227806e7 :
    (13 / 4 : ℚ) * residue (rook 13) + 5 / 2 < doubleRomanNumber (rook 13) := by
  rw [residue_rook13, doubleRomanNumber_rook]; norm_num

end rook

/-! ## The path `P₁₈` -/

section path

/-- In a path, an undominated-from-inside vertex `v ∉ S` has at most one neighbour outside `S`. -/
theorem path_key {n : ℕ} {S : Finset (Fin n)} (hS : IsDominating (pathGraph n) S) {v a b : Fin n}
    (hv : v ∉ S) (ha : a ∉ S) (hb : b ∉ S) (hva : (pathGraph n).Adj v a)
    (hvb : (pathGraph n).Adj v b) : a = b := by
  by_contra hab
  rcases hS v with h | ⟨s, hs, hvs⟩
  · exact hv h
  · rw [pathGraph_adj] at hva hvb hvs
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have : s = a ∨ s = b := by
      rcases hva with h | h <;> rcases hvb with h' | h' <;> rcases hvs with h'' | h'' <;>
        first | (left; ext; omega) | (right; ext; omega)
    rcases this with rfl | rfl
    · exact ha hs
    · exact hb hs

/-- **Outer-connected domination in paths**: `|S| ≥ n - 2`. The complement `R` is connected and
every vertex of `R` has at most one neighbour in `R`, so `R` is a vertex or an edge. -/
theorem path_outer_card {n : ℕ} {S : Finset (Fin n)} (hS : IsDominating (pathGraph n) S)
    (hc : ((pathGraph n).induce {v | v ∉ S}).Connected) : n - 2 ≤ S.card := by
  obtain ⟨⟨u, hu⟩⟩ := hc.nonempty
  have hcl : ∀ x : {v | v ∉ S}, x.1 = u ∨ (pathGraph n).Adj u x.1 := by
    intro x
    obtain ⟨p⟩ := hc.preconnected ⟨u, hu⟩ x
    suffices H : ∀ (a b : {v | v ∉ S}) (_ : ((pathGraph n).induce {v | v ∉ S}).Walk a b),
        (a.1 = u ∨ (pathGraph n).Adj u a.1) → (b.1 = u ∨ (pathGraph n).Adj u b.1) from
      H _ _ p (Or.inl rfl)
    intro a b q
    induction q with
    | nil => exact id
    | @cons a' b' c' hadj q ih =>
      intro ha
      apply ih
      have hadj' : (pathGraph n).Adj a'.1 b'.1 := hadj
      rcases ha with h | h
      · right; rw [← h]; exact hadj'
      · left; exact path_key hS a'.2 b'.2 hu hadj' h.symm
  have hsub : ∀ x y : Fin n, x ∉ S → y ∉ S → x ≠ u → y ≠ u → x = y := fun x y hx hy hxu hyu =>
    path_key hS hu hx hy ((hcl ⟨x, hx⟩).resolve_left hxu) ((hcl ⟨y, hy⟩).resolve_left hyu)
  have hcompl : Sᶜ.card ≤ 2 := by
    by_cases hex : ∃ x, x ∉ S ∧ x ≠ u
    · obtain ⟨x, hx, hxu⟩ := hex
      calc Sᶜ.card ≤ ({u, x} : Finset (Fin n)).card := card_le_card fun y hy => by
              rw [mem_compl] at hy
              by_cases hyu : y = u
              · simp [hyu]
              · simp [hsub y x hy hx hyu hxu]
        _ ≤ 2 := card_le_two
    · push Not at hex
      calc Sᶜ.card ≤ ({u} : Finset (Fin n)).card := card_le_card fun y hy => by
              rw [mem_compl] at hy
              simp [hex y hy]
        _ ≤ 2 := by simp
  rw [card_compl, Fintype.card_fin] at hcompl
  omega

/-- Witness: everything except the edge `{8, 9}`. -/
def S18 : Finset (Fin 18) := univ.filter fun v => v ≠ 8 ∧ v ≠ 9

theorem S18_card : S18.card = 16 := by decide +kernel

theorem S18_dom : IsDominating (pathGraph 18) S18 := by
  have h : ∀ v : Fin 18, v ∈ S18 ∨ ∃ u ∈ S18, v.val + 1 = u.val ∨ u.val + 1 = v.val := by
    decide +kernel
  intro v
  rcases h v with h | ⟨u, hu, hvu⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, hu, pathGraph_adj.2 hvu⟩

theorem S18_conn : ((pathGraph 18).induce {v | v ∉ S18}).Connected := by
  have hmem : ∀ v : Fin 18, v ∉ S18 → v.val = 8 ∨ v.val = 9 := by decide +kernel
  have h8 : (8 : Fin 18) ∉ S18 := by decide +kernel
  have : Nonempty {v | v ∉ S18} := ⟨⟨8, h8⟩⟩
  refine ⟨fun x y => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]
  · apply Adj.reachable
    show (pathGraph 18).Adj x.1 y.1
    rw [pathGraph_adj]
    have hx := hmem x.1 x.2
    have hy := hmem y.1 y.2
    have hne : x.1.val ≠ y.1.val := fun h => hxy (Subtype.ext (Fin.ext h))
    omega

/-- **`γ_oc(P₁₈) = 16`.** -/
theorem outerConnected_P18 : outerConnectedNumber (pathGraph 18) = 16 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S18, S18_card, S18_dom, S18_conn⟩
  · exact le_csInf ⟨_, S18, S18_card, S18_dom, S18_conn⟩ fun k ⟨S, hk, hS, hc⟩ => by
      have := path_outer_card hS hc
      omega

def romanP (v : Fin 18) : ℕ := if v.val % 3 = 1 then 2 else 0

theorem roman_P18_le : romanNumber (pathGraph 18) ≤ 12 := by
  have h : ∀ v : Fin 18, romanP v = 0 → ∃ u : Fin 18,
      (v.val + 1 = u.val ∨ u.val + 1 = v.val) ∧ romanP u = 2 := by decide +kernel
  have hw : ∑ v, romanP v = 12 := by decide +kernel
  refine Nat.sInf_le ⟨romanP, ⟨fun v => by unfold romanP; split_ifs <;> omega, fun v hv => ?_⟩, hw⟩
  obtain ⟨u, hu, h2⟩ := h v hv
  exact ⟨u, pathGraph_adj.2 hu, h2⟩

def dRomanP (v : Fin 18) : ℕ := if v.val % 3 = 1 then 3 else 0

theorem doubleRoman_P18_le : doubleRomanNumber (pathGraph 18) ≤ 18 := by
  have h : ∀ v : Fin 18, dRomanP v = 0 → ∃ u : Fin 18,
      (v.val + 1 = u.val ∨ u.val + 1 = v.val) ∧ dRomanP u = 3 := by decide +kernel
  have hw : ∑ v, dRomanP v = 18 := by decide +kernel
  refine Nat.sInf_le ⟨dRomanP, ⟨fun v => by unfold dRomanP; split_ifs <;> omega,
    fun v hv => Or.inl ?_, fun v hv => ?_⟩, hw⟩
  · obtain ⟨u, hu, h3⟩ := h v hv
    exact ⟨u, pathGraph_adj.2 hu, h3⟩
  · exfalso; unfold dRomanP at hv; split_ifs at hv; omega

/-- **`b2dcf079` refuted** on `P₁₈`: `γ_oc = 16 > 15.75 ≥ (11/8)·γ_R - 3/4`. -/
theorem refute_b2dcf079 :
    (11 / 8 : ℚ) * romanNumber (pathGraph 18) - 3 / 4 < outerConnectedNumber (pathGraph 18) := by
  rw [outerConnected_P18]
  have : (romanNumber (pathGraph 18) : ℚ) ≤ 12 := by exact_mod_cast roman_P18_le
  push_cast
  linarith

/-- **`4df337b2` refuted** on `P₁₈`: `γ_oc = 16 > 15.75 ≥ (11/12)·γ_dR - 3/4`. -/
theorem refute_4df337b2 :
    (11 / 12 : ℚ) * doubleRomanNumber (pathGraph 18) - 3 / 4 <
      outerConnectedNumber (pathGraph 18) := by
  rw [outerConnected_P18]
  have : (doubleRomanNumber (pathGraph 18) : ℚ) ≤ 18 := by exact_mod_cast doubleRoman_P18_le
  push_cast
  linarith

end path

/-! ## The cycle `C₅₉` -/

section cycle

open Fin.CommRing

theorem c_adj {v w : Fin 59} : (cycleGraph 59).Adj v w ↔ w = v + 1 ∨ w = v - 1 := by
  rw [cycleGraph_adj (n := 57)]
  constructor
  · rintro (h | h)
    · right; rw [eq_sub_iff_add_eq, ← h]; ring
    · left; rw [← h]; ring
  · rintro (h | h)
    · right; rw [h]; ring
    · left; rw [h]; ring

/-- **Restrained domination on `C₅₉`**: `|S| ≥ 21`. Outside vertices have exactly one outside
neighbour, so they pair up (`|V ∖ S| = 2|A|`), and each pair has its own `S`-neighbour (`|A| ≤ |S|`). -/
theorem restrained_C59_lower {S : Finset (Fin 59)} (hS : IsDominating (cycleGraph 59) S)
    (hR : ∀ v, v ∉ S → ∃ u, u ∉ S ∧ (cycleGraph 59).Adj v u) : 21 ≤ S.card := by
  have hdom : ∀ v, v ∉ S → v + 1 ∈ S ∨ v - 1 ∈ S := by
    intro v hv
    rcases hS v with h | ⟨s, hs, hvs⟩
    · exact absurd h hv
    · rcases c_adj.1 hvs with rfl | rfl
      · exact Or.inl hs
      · exact Or.inr hs
  have hres : ∀ v, v ∉ S → v + 1 ∉ S ∨ v - 1 ∉ S := by
    intro v hv
    obtain ⟨u, hu, hvu⟩ := hR v hv
    rcases c_adj.1 hvu with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
  set A := univ.filter fun v : Fin 59 => v ∉ S ∧ v + 1 ∉ S with hA
  set B := univ.filter fun v : Fin 59 => v ∉ S ∧ v - 1 ∉ S with hB
  have hAB : Sᶜ = A ∪ B := by
    ext v
    simp only [mem_compl, mem_union, hA, hB, mem_filter, mem_univ, true_and]
    constructor
    · intro hv
      rcases hres v hv with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [hA, hB, mem_filter, mem_univ, true_and] at hvA hvB
    rcases hdom v hvA.1 with h | h
    · exact hvA.2 h
    · exact hvB.2 h
  have hBA : B = A.map (Equiv.addRight (1 : Fin 59)).toEmbedding := by
    ext w
    simp only [hA, hB, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding,
      Equiv.coe_addRight]
    constructor
    · rintro ⟨hw, hw1⟩
      exact ⟨w - 1, ⟨hw1, by simpa using hw⟩, by ring⟩
    · rintro ⟨v, ⟨hv, hv1⟩, rfl⟩
      exact ⟨hv1, by simpa using hv⟩
  have hAS : A.map (Equiv.addRight (-1 : Fin 59)).toEmbedding ⊆ S := by
    intro s hs
    simp only [hA, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding,
      Equiv.coe_addRight] at hs
    obtain ⟨v, ⟨hv, hv1⟩, rfl⟩ := hs
    rcases hdom v hv with h | h
    · exact absurd h hv1
    · simpa [sub_eq_add_neg] using h
  have h1 : Sᶜ.card = 2 * A.card := by
    rw [hAB, card_union_of_disjoint hdisj, hBA, card_map]; ring
  have h2 : A.card ≤ S.card := by
    have := card_le_card hAS
    rwa [card_map] at this
  have h3 : Sᶜ.card = 59 - S.card := by rw [card_compl, Fintype.card_fin]
  have h4 : S.card ≤ 59 := by simpa using card_le_univ S
  omega

/-- Witness: multiples of 3 together with 58. -/
def S59 : Finset (Fin 59) := univ.filter fun v => v.val % 3 = 0 ∨ v.val = 58

theorem S59_card : S59.card = 21 := by decide +kernel

theorem S59_dom : IsDominating (cycleGraph 59) S59 := by
  have h : ∀ v : Fin 59, v ∈ S59 ∨ v + 1 ∈ S59 ∨ v - 1 ∈ S59 := by decide +kernel
  intro v
  rcases h v with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨v + 1, h, c_adj.2 (Or.inl rfl)⟩
  · exact Or.inr ⟨v - 1, h, c_adj.2 (Or.inr rfl)⟩

theorem S59_res : ∀ v, v ∉ S59 → ∃ u, u ∉ S59 ∧ (cycleGraph 59).Adj v u := by
  have h : ∀ v : Fin 59, v ∉ S59 → v + 1 ∉ S59 ∨ v - 1 ∉ S59 := by decide +kernel
  intro v hv
  rcases h v hv with h | h
  · exact ⟨v + 1, h, c_adj.2 (Or.inl rfl)⟩
  · exact ⟨v - 1, h, c_adj.2 (Or.inr rfl)⟩

/-- **`γ_r(C₅₉) = 21`.** -/
theorem restrained_C59 : restrainedNumber (cycleGraph 59) = 21 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S59, S59_card, S59_dom, S59_res⟩
  · exact le_csInf ⟨_, S59, S59_card, S59_dom, S59_res⟩ fun k ⟨S, hk, hS, hR⟩ =>
      hk ▸ restrained_C59_lower hS hR

theorem c_edist_add (a : Fin 59) (k : ℕ) : (cycleGraph 59).edist a (a + (k : Fin 59)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadj : (cycleGraph 59).edist (a + (k : Fin 59)) (a + ((k + 1 : ℕ) : Fin 59)) ≤ 1 := by
      refine SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl (c_adj.2 (Or.inl ?_)))
      push_cast; ring
    calc (cycleGraph 59).edist a (a + ((k + 1 : ℕ) : Fin 59))
        ≤ (cycleGraph 59).edist a (a + (k : Fin 59)) +
            (cycleGraph 59).edist (a + (k : Fin 59)) (a + ((k + 1 : ℕ) : Fin 59)) :=
          SimpleGraph.edist_triangle
      _ ≤ k + 1 := add_le_add ih hadj
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Burning centres (radius 7, 6, 5, 4, 3, 2) covering `C₅₉`. -/
def centres : Finset (Fin 59) := {7, 21, 33, 43, 51, 57}

def radius (v : Fin 59) : ℕ :=
  if v = 7 then 7 else if v = 21 then 6 else if v = 33 then 5 else
  if v = 43 then 4 else if v = 51 then 3 else 2

/-- **`burning(C₅₉) ≤ 8`.** -/
theorem burning_C59_le : BurningSlater.burningNumber (cycleGraph 59) ≤ 8 := by
  have hcov : ∀ v : Fin 59, ∃ s ∈ centres, ∃ k : Fin 8, k.val ≤ radius s ∧
      (v = s + (k.val : Fin 59) ∨ s = v + (k.val : Fin 59)) := by decide +kernel
  have hinj : ∀ a ∈ centres, ∀ b ∈ centres, radius a = radius b → a = b := by decide +kernel
  have hlt : ∀ s ∈ centres, radius s < 8 := by decide +kernel
  refine Nat.sInf_le ⟨centres, radius, fun a ha b hb h => hinj a ha b hb h, hlt, fun v => ?_⟩
  obtain ⟨s, hs, k, hk, hv | hv⟩ := hcov v
  · refine ⟨s, hs, ?_⟩
    rw [hv]
    exact (c_edist_add s k).trans (by exact_mod_cast hk)
  · refine ⟨s, hs, ?_⟩
    have h' : (cycleGraph 59).edist v s ≤ k := by rw [hv]; exact c_edist_add v k
    rw [SimpleGraph.edist_comm]
    exact h'.trans (by exact_mod_cast hk)

/-- **`45c400af` refuted** on `C₅₉`: `burning ≤ 8 < 25/3 = γ_r/3 + 4/3`. -/
theorem refute_45c400af :
    (BurningSlater.burningNumber (cycleGraph 59) : ℚ) <
      (1 / 3 : ℚ) * restrainedNumber (cycleGraph 59) + 4 / 3 := by
  rw [restrained_C59]
  have : (BurningSlater.burningNumber (cycleGraph 59) : ℚ) ≤ 8 := by exact_mod_cast burning_C59_le
  push_cast
  linarith

end cycle

/-! ## Class membership (GraphCalc `nontrivial`, `tree`, `claw_free`, `eulerian`, `subcubic`)

GraphCalc: `nontrivial` = at least two vertices; `claw_free` = no induced `K_{1,3}`;
`eulerian` = `nx.is_eulerian` (connected, every degree even); `subcubic` = maximum degree `≤ 3`;
`tree` = connected and acyclic (Mathlib's `IsTree`). -/

section classes

/-- GraphCalc `nontrivial`: at least two vertices. -/
def IsNontrivial {V : Type*} [Fintype V] (_G : SimpleGraph V) : Prop := 2 ≤ Fintype.card V

/-- GraphCalc `claw_free`: no vertex has three pairwise non-adjacent neighbours. -/
def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- GraphCalc `eulerian` (`nx.is_eulerian`): connected with every degree even. -/
def IsEulerian {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ ∀ v, Even (G.degree v)

/-- GraphCalc `subcubic`: maximum degree at most `3`. -/
def IsSubcubic {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v ≤ 3

theorem rook_nontrivial {n : ℕ} (hn : 2 ≤ n) : IsNontrivial (rook n) := by
  simp only [IsNontrivial, Fintype.card_prod, Fintype.card_fin]
  nlinarith

theorem rook10_nontrivial : IsNontrivial (rook 10) := rook_nontrivial (by norm_num)
theorem rook13_nontrivial : IsNontrivial (rook 13) := rook_nontrivial (by norm_num)

theorem P18_nontrivial : IsNontrivial (pathGraph 18) := by simp [IsNontrivial]

theorem P18_isTree : (pathGraph 18).IsTree := isTree_pathGraph_add_one 17

/-- Every path is claw-free: a vertex of a path has at most two neighbours. -/
theorem pathGraph_clawFree (n : ℕ) : IsClawFree (pathGraph n) := by
  intro v a b c ha hb hc hab hac hbc
  exfalso
  rw [pathGraph_adj] at ha hb hc
  have h1 := Fin.val_ne_of_ne hab
  have h2 := Fin.val_ne_of_ne hac
  have h3 := Fin.val_ne_of_ne hbc
  omega

theorem P18_clawFree : IsClawFree (pathGraph 18) := pathGraph_clawFree 18

theorem C59_nontrivial : IsNontrivial (cycleGraph 59) := by simp [IsNontrivial]

theorem C59_degree (v : Fin 59) : (cycleGraph 59).degree v = 2 := by
  convert cycleGraph_degree_three_le (n := 56) (v := v) using 1

theorem C59_eulerian : IsEulerian (cycleGraph 59) :=
  ⟨connected_cycleGraph_add_one (n := 58), fun v => by rw [C59_degree]; decide⟩

theorem C59_subcubic : IsSubcubic (cycleGraph 59) := fun v => by rw [C59_degree]; omega

/-! ### The five refutations, hypotheses included

Each statement is: the witness lies in the conjecture's hypothesis class `∧` the conclusion fails. -/

/-- `2da0fe6a`: `(nontrivial) ⇒ γ_dR ≤ (21/8)·triameter + 3` fails on `K₁₀ □ K₁₀`. -/
theorem refutes_2da0fe6a : IsNontrivial (rook 10) ∧
    ¬ ((doubleRomanNumber (rook 10) : ℚ) ≤ 21 / 8 * triameter (rook 10) + 3) :=
  ⟨rook10_nontrivial, not_le.2 refute_2da0fe6a⟩

/-- `227806e7`: `(nontrivial) ⇒ γ_dR ≤ (13/4)·residue + 5/2` fails on `K₁₃ □ K₁₃`. -/
theorem refutes_227806e7 : IsNontrivial (rook 13) ∧
    ¬ ((doubleRomanNumber (rook 13) : ℚ) ≤ 13 / 4 * residue (rook 13) + 5 / 2) :=
  ⟨rook13_nontrivial, not_le.2 refute_227806e7⟩

/-- `b2dcf079`: `(nontrivial ∧ claw_free ∧ tree) ⇒ γ_oc ≤ (11/8)·γ_R - 3/4` fails on `P₁₈`. -/
theorem refutes_b2dcf079 : IsNontrivial (pathGraph 18) ∧ IsClawFree (pathGraph 18) ∧
    (pathGraph 18).IsTree ∧
    ¬ ((outerConnectedNumber (pathGraph 18) : ℚ) ≤ 11 / 8 * romanNumber (pathGraph 18) - 3 / 4) :=
  ⟨P18_nontrivial, P18_clawFree, P18_isTree, not_le.2 refute_b2dcf079⟩

/-- `4df337b2`: `(nontrivial ∧ claw_free ∧ tree) ⇒ γ_oc ≤ (11/12)·γ_dR - 3/4` fails on `P₁₈`. -/
theorem refutes_4df337b2 : IsNontrivial (pathGraph 18) ∧ IsClawFree (pathGraph 18) ∧
    (pathGraph 18).IsTree ∧
    ¬ ((outerConnectedNumber (pathGraph 18) : ℚ) ≤
      11 / 12 * doubleRomanNumber (pathGraph 18) - 3 / 4) :=
  ⟨P18_nontrivial, P18_clawFree, P18_isTree, not_le.2 refute_4df337b2⟩

/-- `45c400af`: `(nontrivial ∧ eulerian ∧ subcubic) ⇒ γ_r/3 + 4/3 ≤ burning` fails on `C₅₉`,
with `burning` the **sequential** (Bonato–Janssen–Roshanbin) burning number. -/
theorem refutes_45c400af : IsNontrivial (cycleGraph 59) ∧ IsEulerian (cycleGraph 59) ∧
    IsSubcubic (cycleGraph 59) ∧
    ¬ ((1 / 3 : ℚ) * restrainedNumber (cycleGraph 59) + 4 / 3 ≤
      BurningSlater.seqBurningNumber (cycleGraph 59)) := by
  refine ⟨C59_nontrivial, C59_eulerian, C59_subcubic, not_le.2 ?_⟩
  rw [← BurningSlater.burningNumber_eq_seqBurningNumber]
  exact refute_45c400af

/-- Same, with GraphCalc's MIP burning number. -/
theorem refutes_45c400af_mip :
    ¬ ((1 / 3 : ℚ) * restrainedNumber (cycleGraph 59) + 4 / 3 ≤
      BurningSlater.mipBurningNumber (cycleGraph 59)) := by
  rw [← BurningSlater.burningNumber_eq_mipBurningNumber]
  exact not_le.2 refute_45c400af

end classes

end LeanSpectral.GraphCalcDom
