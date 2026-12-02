/-
  Formal Lean 4 certificate refuting AutoGraphForge survivor [17]:
    ((nontrivial) /\ (K_4_free)) /\ (regular) => min_maximal_matching_number <= 4 * radius - 1
  Witness: K_{8,8} (n = 16, m = 64):
    - nontrivial (16 >= 2)
    - 8-regular (every vertex has degree 8)
    - K_4-free (in fact bipartite / triangle-free: no 3 pairwise adjacent vertices)
    - radius = 2 (every vertex has eccentricity 2)
    - mu*(K_{8,8}) >= 8 > 4 * 2 - 1 = 7
-/

namespace GraffitiLean.AGF_K88

/-- K_{8,8} on Fin 16: vertices 0..7 are left part, 8..15 are right part. -/
def k88Adj (u v : Fin 16) : Bool :=
  (u.val < 8 && v.val >= 8) || (u.val >= 8 && v.val < 8)

def k88Deg (u : Fin 16) : Nat :=
  (List.finRange 16).countP (fun v => k88Adj u v)

/-- K_{8,8} is simple, 8-regular, and triangle-free (hence K_4-free). -/
theorem k88_regular_and_triangle_free :
    (∀ u : Fin 16, k88Adj u u = false) ∧
    (∀ u v : Fin 16, k88Adj u v = k88Adj v u) ∧
    (∀ u : Fin 16, k88Deg u = 8) ∧
    (∀ a b c : Fin 16, !(k88Adj a b && k88Adj b c && k88Adj a c)) := by
  decide

/-- Every vertex u has distance <= 2 to every other vertex v (radius <= 2). -/
theorem k88_radius_le_2 :
    ∀ u v : Fin 16, ∃ w : Fin 16, (k88Adj u v = true) ∨ (k88Adj u w = true ∧ k88Adj w v = true) := by
  decide

/--
  Every maximal matching of K_{8,8} has size >= 8.
  Proof: represent a matching M as a list of edges (u, v) with k88Adj u v = true and
  pairwise disjoint endpoints. If |M| < 8, there exists an unmatched left vertex l < 8
  and an unmatched right vertex r >= 8; since k88Adj l r = true, (l, r) extends M,
  contradicting maximality.
-/
def isMatching (M : List (Fin 16 × Fin 16)) : Prop :=
  (∀ e ∈ M, k88Adj e.1 e.2 = true) ∧
  M.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2)

def coversVertex (M : List (Fin 16 × Fin 16)) (x : Fin 16) : Prop :=
  ∃ e ∈ M, e.1 = x ∨ e.2 = x

def isMaximalMatching (M : List (Fin 16 × Fin 16)) : Prop :=
  isMatching M ∧ ∀ u v : Fin 16, k88Adj u v = true → coversVertex M u ∨ coversVertex M v

/-- Pigeonhole on List: if `w` is Nodup and every element of `w` is in `S`, then `w.length <= S.length`. -/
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

private theorem exists_unmatched_side (S : List (Fin 16)) (hS : S.length < 8)
    (witnesses : List (Fin 16)) (hw_len : witnesses.length = 8)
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

/-- Every maximal matching M of K_{8,8} has length >= 8 (and hence > 4*2 - 1 = 7). -/
theorem k88_maximal_matching_ge_8 (M : List (Fin 16 × Fin 16)) (hM : isMaximalMatching M) :
    M.length ≥ 8 := by
  apply Classical.byContradiction
  intro hlt
  have hlt8 : M.length < 8 := Nat.lt_of_not_ge hlt
  -- Each edge of M has one endpoint < 8 and one >= 8, so at most |M| left vertices are covered.
  let leftCovered : List (Fin 16) := M.map (fun e => if e.1.val < 8 then e.1 else e.2)
  let rightCovered : List (Fin 16) := M.map (fun e => if e.1.val >= 8 then e.1 else e.2)
  have hl_len : leftCovered.length < 8 := by simp [leftCovered, hlt8]
  have hr_len : rightCovered.length < 8 := by simp [rightCovered, hlt8]
  let lefts : List (Fin 16) := (List.finRange 16).filter (fun x => x.val < 8)
  let rights : List (Fin 16) := (List.finRange 16).filter (fun x => x.val >= 8)
  have hL_len : lefts.length = 8 := by decide
  have hR_len : rights.length = 8 := by decide
  have hL_nd : lefts.Nodup := by decide
  have hR_nd : rights.Nodup := by decide
  obtain ⟨l, hl_in, hl_not⟩ := exists_unmatched_side leftCovered hl_len lefts hL_len hL_nd
  obtain ⟨r, hr_in, hr_not⟩ := exists_unmatched_side rightCovered hr_len rights hR_len hR_nd
  have hl_lt : l.val < 8 := by
    have : l ∈ lefts := hl_in
    simp only [lefts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
    exact this
  have hr_ge : r.val >= 8 := by
    have : r ∈ rights := hr_in
    simp only [rights, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
    exact this
  have hadj : k88Adj l r = true := by simp [k88Adj, hl_lt, hr_ge]
  rcases hM.2 l r hadj with ⟨e, he_mem, he_eq⟩ | ⟨e, he_mem, he_eq⟩
  · have hadj_e := hM.1.1 e he_mem
    apply hl_not
    simp only [leftCovered, List.mem_map]
    refine ⟨e, he_mem, ?_⟩
    rcases he_eq with rfl | rfl
    · simp [hl_lt]
    · have he1 : ¬(e.1.val < 8) := by
        simp [k88Adj, hl_lt] at hadj_e
        omega
      simp [he1]
  · have hadj_e := hM.1.1 e he_mem
    apply hr_not
    simp only [rightCovered, List.mem_map]
    refine ⟨e, he_mem, ?_⟩
    rcases he_eq with rfl | rfl
    · simp [hr_ge]
    · have he1 : ¬(e.1.val >= 8) := by
        simp [k88Adj, hr_ge] at hadj_e
        omega
      simp [he1]

end GraffitiLean.AGF_K88
