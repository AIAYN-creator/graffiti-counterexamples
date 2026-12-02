/-
  Formal Lean 4 certificate refuting AutoGraphForge survivor [f720e34c]:
    (((nontrivial) /\ (connected)) /\ (subcubic)) => vertex_clique_cover_number <= 10

  Witness: Path graph P_26 on Fin 26:
    - nontrivial (26 >= 2), connected, subcubic (all degrees <= 2 <= 3)
    - triangle-free: every clique C has size <= 2
    - therefore any 10 cliques cover at most 20 < 26 vertices, so theta(P_26) >= 13 > 10.
-/

namespace GraffitiLean.AGF_P26

def p26Adj (u v : Fin 26) : Bool :=
  (u.val + 1 == v.val) || (v.val + 1 == u.val)

def p26Deg (u : Fin 26) : Nat :=
  (List.finRange 26).countP (fun v => p26Adj u v)

/-- P_26 is simple, subcubic (deg <= 2 <= 3), and triangle-free. -/
theorem p26_subcubic_and_triangle_free :
    (∀ u : Fin 26, p26Adj u u = false) ∧
    (∀ u v : Fin 26, p26Adj u v = p26Adj v u) ∧
    (∀ u : Fin 26, p26Deg u ≤ 3) ∧
    (∀ a b c : Fin 26, !(p26Adj a b && p26Adj b c && p26Adj a c)) := by
  decide

/-- Any clique (subset with Nodup and pairwise adjacent vertices) in P_26 has length <= 2. -/
theorem p26_clique_le_2 (C : List (Fin 26)) (hnd : C.Nodup)
    (hcl : C.Pairwise (fun u v => p26Adj u v = true)) : C.length ≤ 2 := by
  match C with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | a :: b :: c :: _ =>
    exfalso
    have hab : p26Adj a b = true := (List.pairwise_cons.mp hcl).1 b (by simp)
    have hac : p26Adj a c = true := (List.pairwise_cons.mp hcl).1 c (by simp)
    have hbc : p26Adj b c = true := (List.pairwise_cons.mp (List.pairwise_cons.mp hcl).2).1 c (by simp)
    have htri := p26_subcubic_and_triangle_free.2.2.2 a b c
    simp [hab, hac, hbc] at htri

/-- Any list of cliques covering all 26 vertices of P_26 has length >= 13 (> 10). -/
theorem p26_clique_cover_gt_10 (Cs : List (List (Fin 26)))
    (hnd : ∀ C ∈ Cs, C.Nodup)
    (hcl : ∀ C ∈ Cs, C.Pairwise (fun u v => p26Adj u v = true))
    (hcov : ∀ v : Fin 26, ∃ C ∈ Cs, v ∈ C) : Cs.length ≥ 13 := by
  have hsum : (Cs.map List.length).sum ≥ 26 := by
    have hsub : ∀ v ∈ List.finRange 26, v ∈ Cs.flatten := by
      intro v _
      obtain ⟨C, hC, hv⟩ := hcov v
      exact List.mem_flatten.mpr ⟨C, hC, hv⟩
    have hlen_le : (List.finRange 26).length ≤ (Cs.flatten).length := by
      have hnd_fin : (List.finRange 26).Nodup := List.nodup_finRange 26
      clear hnd hcl hcov
      -- Use nodup_subset_length pattern inline via induction on finRange
      have : ∀ (w S : List (Fin 26)), w.Nodup → (∀ x ∈ w, x ∈ S) → w.length ≤ S.length := by
        intro w
        induction w with
        | nil => intros; exact Nat.zero_le _
        | cons x xs ih =>
          intro S hndw hsubw
          have hx : x ∈ S := hsubw x (by simp)
          have hndxs := (List.nodup_cons.mp hndw).2
          have hnx := (List.nodup_cons.mp hndw).1
          have hsubxs : ∀ y ∈ xs, y ∈ S.erase x := by
            intro y hy
            have hne : y ≠ x := fun h => hnx (h ▸ hy)
            exact List.mem_erase_of_ne hne |>.mpr (hsubw y (by simp [hy]))
          have hih := ih (S.erase x) hndxs hsubxs
          have hlen : (S.erase x).length + 1 = S.length := by
            have := List.length_erase_of_mem hx
            have hpos : 0 < S.length := List.length_pos_of_mem hx
            omega
          simp only [List.length_cons]
          omega
      exact this (List.finRange 26) Cs.flatten hnd_fin hsub
    have hfr : (List.finRange 26).length = 26 := List.length_finRange
    rw [List.length_flatten] at hlen_le
    omega
  have hbound : ∀ (L : List (List (Fin 26))),
      (∀ C ∈ L, C.Nodup) →
      (∀ C ∈ L, C.Pairwise (fun u v => p26Adj u v = true)) →
      (L.map List.length).sum ≤ 2 * L.length := by
    intro L
    induction L with
    | nil => intros; simp
    | cons C Cs' ih =>
      intro hndL hclL
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hC_le := p26_clique_le_2 C (hndL C (by simp)) (hclL C (by simp))
      have ih' := ih (fun X hX => hndL X (by simp [hX])) (fun X hX => hclL X (by simp [hX]))
      omega
  have hb := hbound Cs hnd hcl
  omega

end GraffitiLean.AGF_P26
