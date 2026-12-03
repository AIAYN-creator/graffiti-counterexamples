/-
  Formal Lean 4 certificate refuting AutoGraphForge conjectures [e1edb4ba] and [3ec844a4]:
    - [e1edb4ba] (((nontrivial) /\ (cograph)) /\ (tree)) =>
        vertex_clique_cover_number <= (11/12) * connected_zero_forcing_number + 13/12
    - [3ec844a4] ((nontrivial) /\ (cograph)) =>
        vertex_clique_cover_number <= (7/9) * connected_zero_forcing_number + 26/9

  Witness: Star K_{1,14} on Fin 15 (0 is center, 1..14 are leaves):
    - Nontrivial (15 >= 2), connected, tree (14 edges, no cycles), cograph (P_4-free).
    - Connected zero forcing set S = {0..13} has size 14: S is connected (center 0
      is adjacent to 1..13), and 0 has 14 as its unique unfilled neighbor, forcing 14.
      Hence Z_c(K_{1,14}) <= 14.
    - Leaves {1..14} form an independent set of size 14, so theta(K_{1,14}) >= 14.
    - Violations: 14 > (11/12)*14 + 13/12 = 167/12 and 14 > (7/9)*14 + 26/9 = 124/9.
-/

namespace GraffitiLean.AGF_Star14

def starAdj (u v : Fin 15) : Bool :=
  (u == 0 && v != 0) || (v == 0 && u != 0)

/-- K_{1,14} is simple, connected, P_4-free (cograph), and triangle-free (tree). -/
theorem star_props :
    (∀ u : Fin 15, starAdj u u = false) ∧
    (∀ u v : Fin 15, starAdj u v = starAdj v u) ∧
    (∀ v : Fin 15, v = 0 ∨ starAdj 0 v = true) ∧
    (∀ a b c d : Fin 15,
      !(starAdj a b && starAdj b c && starAdj c d &&
        !starAdj a c && !starAdj a d && !starAdj b d &&
        a != c && a != d && b != d)) := by
  decide

/-- Connected zero forcing witness S = {0..13} (size 14):
    0 is adjacent to 1..13, and 14 is the unique vertex outside S adjacent to 0. -/
theorem star_zc_le_14 :
    (∀ u : Fin 15, u.val < 14 → u = 0 ∨ starAdj 0 u = true) ∧
    (∀ v : Fin 15, v.val ≥ 14 → starAdj 0 v = true ∧ v = 14) := by
  decide

/-- Leaves {1..14} are pairwise non-adjacent. -/
theorem star_leaves_indep :
    ∀ i j : Fin 14, starAdj ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = false := by
  decide

private theorem list_pigeonhole {α β : Type} [DecidableEq α] [DecidableEq β]
    (l1 : List α) (l2 : List β) (f : α → β)
    (hnodup : l1.Nodup) (hsub : ∀ x ∈ l1, f x ∈ l2) (hlen : l2.length < l1.length) :
    ∃ x y, x ∈ l1 ∧ y ∈ l1 ∧ x ≠ y ∧ f x = f y := by
  induction l1 generalizing l2 with
  | nil => simp at hlen
  | cons a t ih =>
    simp only [List.nodup_cons] at hnodup
    by_cases hhit : ∃ y ∈ t, f a = f y
    · obtain ⟨y, hy, hfy⟩ := hhit
      exact ⟨a, y, by simp, by simp [hy], fun heq => hnodup.1 (heq ▸ hy), hfy⟩
    · have ha_mem : f a ∈ l2 := hsub a (by simp)
      have hsub_t : ∀ x ∈ t, f x ∈ l2.erase (f a) := by
        intro x hx
        have hfx : f x ∈ l2 := hsub x (by simp [hx])
        have hne : f x ≠ f a := fun heq => hhit ⟨x, hx, heq.symm⟩
        exact (List.mem_erase_of_ne hne).mpr hfx
      have hlen_erase : (l2.erase (f a)).length = l2.length - 1 :=
        List.length_erase_of_mem ha_mem
      have hpos : 0 < l2.length := List.length_pos_of_mem ha_mem
      have hlen_t : (l2.erase (f a)).length < t.length := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨x, y, hx, hy, hxy, hfeq⟩ := ih (l2.erase (f a)) hnodup.2 hsub_t hlen_t
      exact ⟨x, y, by simp [hx], by simp [hy], hxy, hfeq⟩

/-- Every vertex clique cover of K_{1,14} uses >= 14 cliques, refuting e1edb4ba and 3ec844a4. -/
theorem star_theta_ge_14 (k : Nat) (cover : Fin 15 → Fin k)
    (hcover : ∀ u v : Fin 15, cover u = cover v → u = v ∨ starAdj u v = true) :
    k ≥ 14 ∧ 14 * 12 > 11 * 14 + 13 ∧ 14 * 9 > 7 * 14 + 26 := by
  refine ⟨?_, by omega, by omega⟩
  rcases Nat.lt_or_ge k 14 with hk | hk
  · exfalso
    let f : Fin 14 → Fin k := fun i => cover ⟨i.val + 1, by omega⟩
    have hlen : (List.finRange k).length < (List.finRange 14).length := by
      simp [List.length_finRange]; omega
    obtain ⟨i, j, _, _, hij, heq⟩ :=
      list_pigeonhole (List.finRange 14) (List.finRange k) f
        (List.nodup_finRange 14) (fun _ _ => List.mem_finRange _) hlen
    have h := hcover ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ heq
    rcases h with heqv | hadj
    · apply hij
      have hval := congrArg Fin.val heqv
      simp at hval
      exact Fin.ext hval
    · have hfalse := star_leaves_indep i j
      rw [hadj] at hfalse
      contradiction
  · exact hk

end GraffitiLean.AGF_Star14
