/-
  Formal Lean 4 certificate refuting AutoGraphForge survivor [1bc05f9a]:
    ((nontrivial) /\ (bipartite)) => min_maximal_matching_number <= (3/4)*i + 11/2
  Witness: Crown graph Cr(10) = K_{10,10} - M (n = 20, m = 90):
    - nontrivial (20 >= 2)
    - bipartite (left 0..9, right 10..19)
    - independent domination number i(Cr(10)) <= 2 (witness S = {0, 10})
    - every maximal matching M has |M| >= 9, whereas (3/4)*2 + 11/2 = 7 (4*9 = 36 > 28 = 3*2 + 22).
-/

namespace GraffitiLean.AGF_Crown10

/-- Cr(10) on Fin 20: u < 10 adjacent to v >= 10 iff v.val != u.val + 10. -/
def crAdj (u v : Fin 20) : Bool :=
  (u.val < 10 && v.val >= 10 && v.val != u.val + 10) ||
  (v.val < 10 && u.val >= 10 && u.val != v.val + 10)

/-- Cr(10) is simple and bipartite (no edge inside 0..9 or inside 10..19). -/
theorem cr_simple_and_bipartite :
    (∀ u : Fin 20, crAdj u u = false) ∧
    (∀ u v : Fin 20, crAdj u v = crAdj v u) ∧
    (∀ u v : Fin 20, crAdj u v = true → (u.val < 10 ↔ v.val >= 10)) := by
  decide

/-- S = {0, 10} is an independent dominating set of Cr(10), so i(Cr(10)) <= 2. -/
theorem cr_indep_dom_le_2 :
    crAdj ⟨0, by decide⟩ ⟨10, by decide⟩ = false ∧
    (∀ v : Fin 20, v.val = 0 ∨ v.val = 10 ∨ crAdj ⟨0, by decide⟩ v = true ∨ crAdj ⟨10, by decide⟩ v = true) := by
  decide

def isMatching (M : List (Fin 20 × Fin 20)) : Prop :=
  (∀ e ∈ M, crAdj e.1 e.2 = true) ∧
  M.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2)

def coversVertex (M : List (Fin 20 × Fin 20)) (x : Fin 20) : Prop :=
  ∃ e ∈ M, e.1 = x ∨ e.2 = x

def isMaximalMatching (M : List (Fin 20 × Fin 20)) : Prop :=
  isMatching M ∧ ∀ u v : Fin 20, crAdj u v = true → coversVertex M u ∨ coversVertex M v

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

/-- If |S| <= 8 and `witnesses` has 10 Nodup elements, there are two distinct missing elements. -/
private theorem exists_two_unmatched (S : List (Fin 20)) (hS : S.length ≤ 8)
    (witnesses : List (Fin 20)) (hw_len : witnesses.length = 10) (hw_nd : witnesses.Nodup) :
    ∃ x ∈ witnesses, ∃ y ∈ witnesses, x ≠ y ∧ x ∉ S ∧ y ∉ S := by
  apply Classical.byContradiction
  intro hno
  -- At most 1 element of witnesses is outside S; if one exists, erasing it leaves >= 9 elements all in S.
  have hcase : (∀ x ∈ witnesses, x ∈ S) ∨ (∃ x0 ∈ witnesses, x0 ∉ S ∧ ∀ y ∈ witnesses, y ≠ x0 → y ∈ S) := by
    by_cases hall : ∀ x ∈ witnesses, x ∈ S
    · exact Or.inl hall
    · right
      have hex : ∃ x0 ∈ witnesses, x0 ∉ S := by
        apply Classical.byContradiction
        intro hn
        apply hall
        intro x hx
        apply Classical.byContradiction
        intro hnx
        exact hn ⟨x, hx, hnx⟩
      obtain ⟨x0, hx0, hnx0⟩ := hex
      refine ⟨x0, hx0, hnx0, ?_⟩
      intro y hy hne
      apply Classical.byContradiction
      intro hny
      exact hno ⟨x0, hx0, y, hy, hne.symm, hnx0, hny⟩
  rcases hcase with hall | ⟨x0, hx0, _, hrest⟩
  · have hle := nodup_subset_length witnesses S hw_nd hall
    omega
  · have hnd' : (witnesses.erase x0).Nodup := hw_nd.erase x0
    have hsub' : ∀ y ∈ witnesses.erase x0, y ∈ S := by
      intro y hy
      have hne : y ≠ x0 := fun heq => hw_nd.not_mem_erase (heq ▸ hy)
      exact hrest y (List.mem_of_mem_erase hy) hne
    have hle := nodup_subset_length (witnesses.erase x0) S hnd' hsub'
    have hlen : (witnesses.erase x0).length + 1 = witnesses.length := by
      have := List.length_erase_of_mem hx0
      have hpos : 0 < witnesses.length := List.length_pos_of_mem hx0
      omega
    omega

private theorem exists_one_unmatched (S : List (Fin 20)) (hS : S.length ≤ 8)
    (witnesses : List (Fin 20)) (hw_len : witnesses.length = 10) (hw_nd : witnesses.Nodup) :
    ∃ x ∈ witnesses, x ∉ S := by
  obtain ⟨x, hx, _, _, _, hnx, _⟩ := exists_two_unmatched S hS witnesses hw_len hw_nd
  exact ⟨x, hx, hnx⟩

/-- Every maximal matching M of Cr(10) has length >= 9 (refuting mu* <= (3/4)*2 + 11/2 = 7). -/
theorem cr_maximal_matching_ge_9 (M : List (Fin 20 × Fin 20)) (hM : isMaximalMatching M) :
    M.length ≥ 9 := by
  apply Classical.byContradiction
  intro hlt
  have hle8 : M.length ≤ 8 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  let leftCovered : List (Fin 20) := M.map (fun e => if e.1.val < 10 then e.1 else e.2)
  let rightCovered : List (Fin 20) := M.map (fun e => if e.1.val >= 10 then e.1 else e.2)
  have hl_len : leftCovered.length ≤ 8 := by simp [leftCovered, hle8]
  have hr_len : rightCovered.length ≤ 8 := by simp [rightCovered, hle8]
  let lefts : List (Fin 20) := (List.finRange 20).filter (fun x => x.val < 10)
  let rights : List (Fin 20) := (List.finRange 20).filter (fun x => x.val >= 10)
  have hL_len : lefts.length = 10 := by decide
  have hR_len : rights.length = 10 := by decide
  have hL_nd : lefts.Nodup := by decide
  have hR_nd : rights.Nodup := by decide
  obtain ⟨l1, hl1_in, l2, hl2_in, hne, hl1_not, hl2_not⟩ :=
    exists_two_unmatched leftCovered hl_len lefts hL_len hL_nd
  obtain ⟨r, hr_in, hr_not⟩ :=
    exists_one_unmatched rightCovered hr_len rights hR_len hR_nd
  have hl1_lt : l1.val < 10 := by
    have : l1 ∈ lefts := hl1_in
    simp only [lefts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
    exact this
  have hl2_lt : l2.val < 10 := by
    have : l2 ∈ lefts := hl2_in
    simp only [lefts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
    exact this
  have hr_ge : r.val >= 10 := by
    have : r ∈ rights := hr_in
    simp only [rights, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
    exact this
  -- Since l1 != l2, at least one of them is not r - 10, so it is adjacent to r.
  have hadj_or : crAdj l1 r = true ∨ crAdj l2 r = true := by
    by_cases h1 : r.val = l1.val + 10
    · right
      have h2 : r.val ≠ l2.val + 10 := by
        intro heq
        apply hne
        apply Fin.ext
        omega
      simp [crAdj, hl2_lt, hr_ge, h2]
    · left
      simp [crAdj, hl1_lt, hr_ge, h1]
  have check_uncovered : ∀ l : Fin 20, l.val < 10 → l ∉ leftCovered → crAdj l r = true → False := by
    intro l hl_lt hl_not hadj
    rcases hM.2 l r hadj with ⟨e, he_mem, he_eq⟩ | ⟨e, he_mem, he_eq⟩
    · have hadj_e := hM.1.1 e he_mem
      apply hl_not
      simp only [leftCovered, List.mem_map]
      refine ⟨e, he_mem, ?_⟩
      rcases he_eq with rfl | rfl
      · simp [hl_lt]
      · have he1 : ¬(e.1.val < 10) := by
          simp [crAdj, hl_lt] at hadj_e
          omega
        simp [he1]
    · have hadj_e := hM.1.1 e he_mem
      apply hr_not
      simp only [rightCovered, List.mem_map]
      refine ⟨e, he_mem, ?_⟩
      rcases he_eq with rfl | rfl
      · simp [hr_ge]
      · have he1 : ¬(e.1.val >= 10) := by
          simp [crAdj, hr_ge] at hadj_e
          omega
        simp [he1]
  rcases hadj_or with h1 | h2
  · exact check_uncovered l1 hl1_lt hl1_not h1
  · exact check_uncovered l2 hl2_lt hl2_not h2

end GraffitiLean.AGF_Crown10
