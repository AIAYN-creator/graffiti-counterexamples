/-
  Formal Lean 4 certificate refuting AutoGraphForge conjecture [c5b6f0ad]:
    (((nontrivial) /\ (eulerian)) /\ (triangle_free)) =>
      vertex_clique_cover_number <= ((2 * domination_number) + 6)

  Witness: Subdivision of K_7 (S(K_7)) on Fin 28:
    - Vertices 0..6 are the 7 original vertices of K_7 (degree 6 each).
    - Vertices 7..27 are the 21 subdivision vertices (degree 2 each).
    - Nontrivial (28 >= 2), connected, Eulerian (all degrees 6 or 2, hence even),
      and bipartite (edges only between {0..6} and {7..27}), hence triangle-free.
    - Dominating set D = {0..6} has size 7, so domination_number <= 7.
    - The 21 subdivision vertices {7..27} form an independent set of size 21,
      so any vertex clique cover needs at least 21 cliques: theta(S(K_7)) >= 21.
    - Violation: 21 > 2 * 7 + 6 = 20.
-/

namespace GraffitiLean.AGF_SubdivK7

def subdivEndpoints (k : Nat) : Nat × Nat :=
  if k < 6 then (0, k + 1)
  else if k < 11 then (1, k - 4)
  else if k < 15 then (2, k - 8)
  else if k < 18 then (3, k - 11)
  else if k < 20 then (4, k - 13)
  else (5, 6)

def subdivAdj (u v : Fin 28) : Bool :=
  if u.val < 7 && v.val ≥ 7 then
    let p := subdivEndpoints (v.val - 7)
    u.val == p.1 || u.val == p.2
  else if v.val < 7 && u.val ≥ 7 then
    let p := subdivEndpoints (u.val - 7)
    v.val == p.1 || v.val == p.2
  else false

def subdivDeg (u : Fin 28) : Nat :=
  (List.finRange 28).countP (fun v => subdivAdj u v)

/-- S(K_7) is simple, Eulerian (all degrees positive and even), and dominated by {0..6}. -/
theorem subdiv_props :
    (∀ u : Fin 28, subdivAdj u u = false) ∧
    (∀ u v : Fin 28, subdivAdj u v = subdivAdj v u) ∧
    (∀ u : Fin 28, subdivDeg u > 0 ∧ subdivDeg u % 2 = 0) ∧
    (∀ v : Fin 28, v.val < 7 ∨ ∃ u : Fin 28, u.val < 7 ∧ subdivAdj u v = true) := by
  decide

/-- Every edge of S(K_7) connects {0..6} to {7..27}. -/
theorem subdiv_bipartite {u v : Fin 28} (h : subdivAdj u v = true) :
    (u.val < 7 ∧ v.val ≥ 7) ∨ (v.val < 7 ∧ u.val ≥ 7) := by
  unfold subdivAdj at h
  split at h
  · left; exact ⟨by simp_all, by simp_all⟩
  · split at h
    · right; exact ⟨by simp_all, by simp_all⟩
    · contradiction

/-- S(K_7) is bipartite ({0..6} vs {7..27}) and therefore triangle-free. -/
theorem subdiv_triangle_free :
    ∀ a b c : Fin 28, !(subdivAdj a b && subdivAdj b c && subdivAdj a c) := by
  intro a b c
  cases h1 : subdivAdj a b <;> cases h2 : subdivAdj b c <;> cases h3 : subdivAdj a c <;> simp
  rcases subdiv_bipartite h1 with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;>
  rcases subdiv_bipartite h2 with ⟨hb', hc⟩ | ⟨hc, hb'⟩ <;>
  rcases subdiv_bipartite h3 with ⟨ha', hc'⟩ | ⟨hc', ha'⟩ <;>
  omega

/-- Any two distinct subdivision vertices (7..27) are non-adjacent. -/
theorem subdiv_indep (i j : Fin 21) :
    subdivAdj ⟨i.val + 7, by omega⟩ ⟨j.val + 7, by omega⟩ = false := by
  simp only [subdivAdj]
  have hi : ¬(i.val + 7 < 7) := by omega
  have hj : ¬(j.val + 7 < 7) := by omega
  simp [hi, hj]

/-- Constructive pigeonhole on lists: if l1.length > l2.length and f maps l1 into l2,
    then some two distinct elements of l1 collide under f. -/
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

/-- Every vertex clique cover of S(K_7) uses at least 21 cliques, refuting c5b6f0ad (21 > 2*7 + 6). -/
theorem c5b6f0ad_refuted (k : Nat) (cover : Fin 28 → Fin k)
    (hcover : ∀ u v : Fin 28, cover u = cover v → u = v ∨ subdivAdj u v = true) :
    k ≥ 21 := by
  rcases Nat.lt_or_ge k 21 with hk | hk
  · exfalso
    let f : Fin 21 → Fin k := fun i => cover ⟨i.val + 7, by omega⟩
    have hlen : (List.finRange k).length < (List.finRange 21).length := by
      simp [List.length_finRange]; omega
    obtain ⟨i, j, _, _, hij, heq⟩ :=
      list_pigeonhole (List.finRange 21) (List.finRange k) f
        (List.nodup_finRange 21) (fun _ _ => List.mem_finRange _) hlen
    have h := hcover ⟨i.val + 7, by omega⟩ ⟨j.val + 7, by omega⟩ heq
    rcases h with heqv | hadj
    · apply hij
      have hval := congrArg Fin.val heqv
      simp at hval
      exact Fin.ext hval
    · have hfalse := subdiv_indep i j
      rw [hadj] at hfalse
      contradiction
  · exact hk

end GraffitiLean.AGF_SubdivK7
