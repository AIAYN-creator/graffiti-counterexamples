/-
  Formal Lean 4 certificate refuting AutoGraphForge survivors [97c6a202] and [c9330a46]:
    [97c6a202]: ((nontrivial) /\ (K_4_free)) => min_maximal_matching_number <= 2 * diameter + 7
    [c9330a46]: (((nontrivial) /\ (connected)) /\ (regular)) => min_maximal_matching_number <= 2 * diameter + 7
  Witness: K_{12,12} (n = 24, m = 144):
    - nontrivial (24 >= 2)
    - connected (diameter <= 2)
    - 12-regular (every vertex has degree 12)
    - K_4-free (bipartite / triangle-free)
    - mu*(K_{12,12}) >= 12 > 2 * 2 + 7 = 11
-/

namespace GraffitiLean.AGF_K12_12

/-- K_{12,12} on Fin 24: vertices 0..11 are left part, 12..23 are right part. -/
def k12Adj (u v : Fin 24) : Bool :=
  (u.val < 12 && v.val >= 12) || (u.val >= 12 && v.val < 12)

def k12Deg (u : Fin 24) : Nat :=
  (List.finRange 24).countP (fun v => k12Adj u v)

/-- K_{12,12} is simple, 12-regular, and triangle-free (hence K_4-free). -/
theorem k12_regular_and_triangle_free :
    (∀ u : Fin 24, k12Adj u u = false) ∧
    (∀ u v : Fin 24, k12Adj u v = k12Adj v u) ∧
    (∀ u : Fin 24, k12Deg u = 12) ∧
    (∀ a b c : Fin 24, !(k12Adj a b && k12Adj b c && k12Adj a c)) := by
  decide

/-- Every pair of vertices has distance <= 2 (connected and diameter <= 2). -/
theorem k12_diameter_le_2 :
    ∀ u v : Fin 24, ∃ w : Fin 24, (k12Adj u v = true) ∨ (k12Adj u w = true ∧ k12Adj w v = true) := by
  decide

def isMatching (M : List (Fin 24 × Fin 24)) : Prop :=
  (∀ e ∈ M, k12Adj e.1 e.2 = true) ∧
  M.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2)

def coversVertex (M : List (Fin 24 × Fin 24)) (x : Fin 24) : Prop :=
  ∃ e ∈ M, e.1 = x ∨ e.2 = x

def isMaximalMatching (M : List (Fin 24 × Fin 24)) : Prop :=
  isMatching M ∧ ∀ u v : Fin 24, k12Adj u v = true → coversVertex M u ∨ coversVertex M v

private theorem nodup_subset_length {α : Type} [DecidableEq α] :
    ∀ (w S : List α), w.Nodup → (∀ x ∈ w, x ∈ S) → w.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | a :: w', S, hnd, hsub => by
    have ha : a ∈ S := hsub a (by simp)
    have hnd' : w'.Nodup := (List.nodup_cons.mp hnd).2
    have hna : a ∉ w' := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x ∈ w', x ∈ S.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (by simp [hx]))
    have ih := nodup_subset_length w' (S.erase a) hnd' hsub'
    have hlen : (S.erase a).length + 1 = S.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < S.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem exists_unmatched_side (S : List (Fin 24)) (hS : S.length < 12)
    (witnesses : List (Fin 24)) (hw_len : witnesses.length = 12)
    (hw_nodup : witnesses.Nodup) :
    ∃ x ∈ witnesses, x ∉ S := by
  apply Classical.byContradiction
  intro h
  have hsub : ∀ x ∈ witnesses, x ∈ S := by
    intro x hx
    apply Classical.byContradiction
    intro hnx
    exact h ⟨x, hx, hnx⟩
  have hle := nodup_subset_length witnesses S hw_nodup hsub
  omega

/-- Every maximal matching M of K_{12,12} has length >= 12 (and hence > 2*2 + 7 = 11). -/
theorem k12_maximal_matching_ge_12 (M : List (Fin 24 × Fin 24)) (hM : isMaximalMatching M) :
    M.length ≥ 12 := by
  apply Classical.byContradiction
  intro hlt
  have hlt12 : M.length < 12 := Nat.lt_of_not_ge hlt
  let leftCovered : List (Fin 24) := M.map (fun e => if e.1.val < 12 then e.1 else e.2)
  let rightCovered : List (Fin 24) := M.map (fun e => if e.1.val >= 12 then e.1 else e.2)
  have hl_len : leftCovered.length < 12 := by simp [leftCovered, hlt12]
  have hr_len : rightCovered.length < 12 := by simp [rightCovered, hlt12]
  let lefts : List (Fin 24) := (List.finRange 24).filter (fun x => x.val < 12)
  let rights : List (Fin 24) := (List.finRange 24).filter (fun x => x.val >= 12)
  have hL_len : lefts.length = 12 := by decide
  have hR_len : rights.length = 12 := by decide
  have hL_nd : lefts.Nodup := by decide
  have hR_nd : rights.Nodup := by decide
  obtain ⟨l, hl_in, hl_not⟩ := exists_unmatched_side leftCovered hl_len lefts hL_len hL_nd
  obtain ⟨r, hr_in, hr_not⟩ := exists_unmatched_side rightCovered hr_len rights hR_len hR_nd
  have hl_lt : l.val < 12 := by
    have : l ∈ lefts := hl_in
    simp only [lefts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
    exact this
  have hr_ge : r.val >= 12 := by
    have : r ∈ rights := hr_in
    simp only [rights, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
    exact this
  have hadj : k12Adj l r = true := by simp [k12Adj, hl_lt, hr_ge]
  rcases hM.2 l r hadj with ⟨e, he_mem, he_eq⟩ | ⟨e, he_mem, he_eq⟩
  · have hadj_e := hM.1.1 e he_mem
    apply hl_not
    simp only [leftCovered, List.mem_map]
    refine ⟨e, he_mem, ?_⟩
    rcases he_eq with rfl | rfl
    · simp [hl_lt]
    · have he1 : ¬(e.1.val < 12) := by
        simp [k12Adj, hl_lt] at hadj_e
        omega
      simp [he1]
  · have hadj_e := hM.1.1 e he_mem
    apply hr_not
    simp only [rightCovered, List.mem_map]
    refine ⟨e, he_mem, ?_⟩
    rcases he_eq with rfl | rfl
    · simp [hr_ge]
    · have he1 : ¬(e.1.val >= 12) := by
        simp [k12Adj, hr_ge] at hadj_e
        omega
      simp [he1]

end GraffitiLean.AGF_K12_12
