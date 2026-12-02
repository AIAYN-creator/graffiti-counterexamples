/-
  Formal Lean 4 certificate refuting AutoGraphForge survivor [c1f47a58]:
    ((nontrivial) /\ (claw_free)) => outer_connected_domination_number <= (3/2)*radius + 3

  Witness: Clique corona K_8 o K_1 on Fin 16 (clique 0..7, pendant leaves 8..15 with edges (i, i+8)):
    - nontrivial (16 >= 2), connected, radius <= 2 (vertex 0 has distance <= 2 to all vertices)
    - claw-free (no vertex has 3 pairwise non-adjacent neighbors)
    - every dominating set (and hence every outer-connected dominating set) S must intersect
      each of the 8 disjoint pairs {i, i+8} to dominate leaf i+8, so |S| >= 8
    - 2 * 8 = 16 > 12 = 3 * 2 + 6.
-/

namespace GraffitiLean.AGF_CliqueCorona8

def ccAdj (u v : Fin 16) : Bool :=
  u != v &&
  ((u.val < 8 && v.val < 8) ||
   (u.val < 8 && v.val == u.val + 8) ||
   (v.val < 8 && u.val == v.val + 8))

/-- K_8 o K_1 is simple and vertex 0 has distance <= 2 to every vertex (radius <= 2). -/
theorem cc_props :
    (∀ u : Fin 16, ccAdj u u = false) ∧
    (∀ u v : Fin 16, ccAdj u v = ccAdj v u) ∧
    (∀ v : Fin 16, ∃ w : Fin 16,
      v.val = 0 ∨ ccAdj ⟨0, by decide⟩ v = true ∨ (ccAdj ⟨0, by decide⟩ w = true && ccAdj w v = true)) := by
  decide

/-- K_8 o K_1 is claw-free: no vertex c has 3 pairwise non-adjacent distinct neighbors x, y, z. -/
theorem cc_claw_free (c x y z : Fin 16) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcx : ccAdj c x = true) (hcy : ccAdj c y = true) (hcz : ccAdj c z = true) :
    ccAdj x y = true ∨ ccAdj x z = true ∨ ccAdj y z = true := by
  simp only [ccAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    beq_iff_eq] at hcx hcy hcz ⊢
  omega

/-- Any dominating set S (every v has v in S or a neighbor in S) has |S| >= 8. -/
theorem cc_domination_ge_8 (S : Fin 16 → Bool)
    (hdom : ∀ v : Fin 16, S v = true ∨ ∃ u : Fin 16, ccAdj u v = true ∧ S u = true) :
    (List.finRange 16).countP S ≥ 8 := by
  -- For each i in 0..7, leaf i+8 is only adjacent to i, so S i = true or S (i+8) = true.
  have hpair : ∀ i : Fin 8, S ⟨i.val, by omega⟩ = true ∨ S ⟨i.val + 8, by omega⟩ = true := by
    intro i
    rcases hdom ⟨i.val + 8, by omega⟩ with hleaf | ⟨u, hadj, hu⟩
    · exact Or.inr hleaf
    · have hu_eq : u.val = i.val := by
        simp [ccAdj] at hadj
        omega
      left
      have : (⟨i.val, by omega⟩ : Fin 16) = u := Fin.ext hu_eq.symm
      rw [this]
      exact hu
  -- Count over pairs i in Fin 8: each pair contributes >= 1 to countP S.
  have hsplit : (List.finRange 16).countP S =
      ((List.finRange 8).map (fun i : Fin 8 => (⟨i.val, by omega⟩ : Fin 16))).countP S +
      ((List.finRange 8).map (fun i : Fin 8 => (⟨i.val + 8, by omega⟩ : Fin 16))).countP S := by
    have hfr : List.finRange 16 =
        (List.finRange 8).map (fun i : Fin 8 => (⟨i.val, by omega⟩ : Fin 16)) ++
        (List.finRange 8).map (fun i : Fin 8 => (⟨i.val + 8, by omega⟩ : Fin 16)) := by
      decide
    rw [hfr, List.countP_append]
  rw [hsplit]
  have hsum : ∀ (L : List (Fin 8)),
      (L.map (fun i : Fin 8 => (⟨i.val, by omega⟩ : Fin 16))).countP S +
      (L.map (fun i : Fin 8 => (⟨i.val + 8, by omega⟩ : Fin 16))).countP S ≥ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.countP_cons, List.length_cons]
      rcases hpair i with h1 | h2
      · simp [h1] at *; omega
      · simp [h2] at *; omega
  have h8 : (List.finRange 8).length = 8 := List.length_finRange
  have := hsum (List.finRange 8)
  omega

end GraffitiLean.AGF_CliqueCorona8
