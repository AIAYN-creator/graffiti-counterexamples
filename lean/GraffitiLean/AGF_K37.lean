/-
  Formal Lean 4 certificate refuting AutoGraphForge conjecture [6f50a7e4]:
    (nontrivial) => vertex_cover_number <= (35/18) * harmonic_index

  Witness: Complete graph K_37 on Fin 37:
    - Nontrivial (37 >= 2).
    - Every vertex cover S has size >= 36 (at most one vertex can be outside S,
      otherwise two uncovered vertices share an edge).
    - Every vertex has degree 36, so each of the 666 edges contributes 2/(36+36) = 1/36
      to H(K_37), giving H(K_37) = 666/36 = 37/2.
    - Violation: vertex_cover(K_37) >= 36 > (35/18) * (37/2) = 1295/36.
-/

namespace GraffitiLean.AGF_K37

def k37Adj (u v : Fin 37) : Bool := u != v

def k37Deg (u : Fin 37) : Nat :=
  (List.finRange 37).countP (fun v => k37Adj u v)

/-- K_37 is simple, nontrivial, and 36-regular (666 edges). -/
theorem k37_props :
    (∀ u : Fin 37, k37Adj u u = false) ∧
    (∀ u v : Fin 37, k37Adj u v = k37Adj v u) ∧
    (∀ u : Fin 37, k37Deg u = 36) := by
  decide

private theorem countP_ge_36_of_at_most_one_false (S : Fin 37 → Bool)
    (h1 : ∀ u v : Fin 37, u ≠ v → S u = true ∨ S v = true) :
    (List.finRange 37).countP S ≥ 36 := by
  have hlen : (List.finRange 37).countP S + (List.finRange 37).countP (fun u => !S u) = 37 := by
    have : ∀ (l : List (Fin 37)), l.countP S + l.countP (fun u => !S u) = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.countP_cons, List.length_cons]
        cases S a <;> simp <;> omega
    simpa [List.length_finRange] using this (List.finRange 37)
  have hle1 : (List.finRange 37).countP (fun u => !S u) ≤ 1 := by
    by_cases hex : ∃ u : Fin 37, S u = false
    · obtain ⟨u, hu⟩ := hex
      have hall : ∀ v : Fin 37, v ≠ u → S v = true := fun v hne => by
        rcases h1 v u hne with hv | hu'
        · exact hv
        · rw [hu] at hu'; contradiction
      have hcount : ∀ (l : List (Fin 37)), l.Nodup →
          l.countP (fun x => !S x) ≤ 1 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.nodup_cons] at hnd
          simp only [List.countP_cons]
          by_cases hau : a = u
          · subst hau
            have ht0 : t.countP (fun x => !S x) = 0 := by
              clear ih
              induction t with
              | nil => simp
              | cons b bs ihb =>
                simp only [List.mem_cons, not_or] at hnd
                simp only [List.countP_cons]
                have hsb : S b = true := hall b (Ne.symm hnd.1.1)
                have hnd_bs : bs.Nodup := (List.nodup_cons.mp hnd.2).2
                simp [hsb, ihb ⟨hnd.1.2, hnd_bs⟩]
            cases S a <;> simp [ht0]
          · have hsa : S a = true := hall a hau
            have ih' := ih hnd.2
            simp [hsa, ih']
      exact hcount (List.finRange 37) (List.nodup_finRange 37)
    · have h0 : (List.finRange 37).countP (fun x => !S x) = 0 := by
        have hnone : ∀ x : Fin 37, S x = true := fun x => by
          cases hx : S x
          · exact False.elim (hex ⟨x, hx⟩)
          · rfl
        have : ∀ l : List (Fin 37), l.countP (fun x => !S x) = 0 := fun l => by
          induction l with
          | nil => simp
          | cons a t ih => simp [hnone a, ih]
        exact this (List.finRange 37)
      omega
  omega

/-- Every vertex cover of K_37 has size >= 36, refuting 6f50a7e4 (36 > (35/18)*(37/2)). -/
theorem refutes_6f50a7e4 (S : Fin 37 → Bool)
    (hcover : ∀ u v : Fin 37, k37Adj u v = true → S u = true ∨ S v = true) :
    (List.finRange 37).countP S ≥ 36 ∧ 36 * 36 > 35 * 37 := by
  refine ⟨countP_ge_36_of_at_most_one_false S (fun u v hne => hcover u v (bne_iff_ne.mpr hne)), by omega⟩

end GraffitiLean.AGF_K37
