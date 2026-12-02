/-
  Formal Lean 4 certificate refuting 5 AutoGraphForge conjectures via the Grötzsch graph M_4 (n = 11):
    - [f81bcfc1] ((nontrivial) /\ (triangle_free)) => chromatic_number <= 3
    - [e94b4e99] (nontrivial) => chromatic_number <= (3/2) * clique_number
    - [63d03805] ((nontrivial) /\ (triangle_free)) => chromatic_number <= 2 * clique_number - 1
    - [c4fb0a62] ((nontrivial) /\ (K_4_free)) => chromatic_number <= clique_number + 1
    - [3c780930] ((nontrivial) /\ (triangle_free)) => chromatic_number <= burning_number

  Witness: Grötzsch graph (Mycielskian M_4 of C_5) on Fin 11:
    - 0..4: C_5; 5..9: shadow vertices; 10: apex adjacent to 5..9.
    - Nontrivial (11 >= 2), connected, triangle-free (hence K_4-free and clique_number <= 2).
    - Radius <= 2 (apex 10 reaches every vertex in <= 2 steps), hence burning_number <= 3.
    - Chromatic number >= 4 (no proper 3-coloring exists).
    - Violations: 4 > 3, 4 > (3/2)*2, 4 > 2*2 - 1, 4 > 2 + 1, and 4 > 3 >= burning_number.
-/

namespace GraffitiLean.AGF_Grotzsch

def grotzschAdj (u v : Fin 11) : Bool :=
  let a := u.val
  let b := v.val
  if a < 5 && b < 5 then
    (a + 1) % 5 == b || (b + 1) % 5 == a
  else if a < 5 && b ≥ 5 && b < 10 then
    let j := b - 5
    (j + 1) % 5 == a || (j + 4) % 5 == a
  else if b < 5 && a ≥ 5 && a < 10 then
    let i := a - 5
    (i + 1) % 5 == b || (i + 4) % 5 == b
  else if a == 10 && b ≥ 5 && b < 10 then
    true
  else if b == 10 && a ≥ 5 && a < 10 then
    true
  else false

/-- Grötzsch graph is simple, triangle-free, and has radius <= 2 (apex 10 reaches all vertices in <= 2 steps,
    so burning_number <= 3). -/
theorem grotzsch_props :
    (∀ u : Fin 11, grotzschAdj u u = false) ∧
    (∀ u v : Fin 11, grotzschAdj u v = grotzschAdj v u) ∧
    (∀ a b c : Fin 11, !(grotzschAdj a b && grotzschAdj b c && grotzschAdj a c)) ∧
    (∀ v : Fin 11, v = 10 ∨ grotzschAdj 10 v = true ∨
      ∃ u : Fin 11, grotzschAdj 10 u = true ∧ grotzschAdj u v = true) := by
  decide

/-- Key 729-case lemma on C_5: for any proper 3-coloring of C_5 and any color c10 for the apex,
    some shadow vertex 5 + i sees all 3 colors among its neighbors (10, (i+1)%5, (i+4)%5). -/
private theorem c5_shadow_blocked :
    ∀ c0 c1 c2 c3 c4 c10 : Fin 3,
      (c0 ≠ c1 ∧ c1 ≠ c2 ∧ c2 ≠ c3 ∧ c3 ≠ c4 ∧ c4 ≠ c0) →
      (c10 ≠ c1 ∧ c10 ≠ c4 ∧ c1 ≠ c4) ∨
      (c10 ≠ c2 ∧ c10 ≠ c0 ∧ c2 ≠ c0) ∨
      (c10 ≠ c3 ∧ c10 ≠ c1 ∧ c3 ≠ c1) ∨
      (c10 ≠ c4 ∧ c10 ≠ c2 ∧ c4 ≠ c2) ∨
      (c10 ≠ c0 ∧ c10 ≠ c3 ∧ c0 ≠ c3) := by
  decide

private theorem shadow_color_contra (x a b c10 : Fin 3)
    (hx10 : x ≠ c10) (hxa : x ≠ a) (hxb : x ≠ b)
    (h1 : c10 ≠ a) (h2 : c10 ≠ b) (h3 : a ≠ b) : False := by
  omega

/-- Grötzsch graph is not 3-colorable (chromatic_number >= 4). -/
theorem grotzsch_not_3_colorable (c : Fin 11 → Fin 3)
    (hproper : ∀ u v : Fin 11, grotzschAdj u v = true → c u ≠ c v) : False := by
  have hc01 : c 0 ≠ c 1 := hproper 0 1 (by decide)
  have hc12 : c 1 ≠ c 2 := hproper 1 2 (by decide)
  have hc23 : c 2 ≠ c 3 := hproper 2 3 (by decide)
  have hc34 : c 3 ≠ c 4 := hproper 3 4 (by decide)
  have hc40 : c 4 ≠ c 0 := hproper 4 0 (by decide)
  rcases c5_shadow_blocked (c 0) (c 1) (c 2) (c 3) (c 4) (c 10)
      ⟨hc01, hc12, hc23, hc34, hc40⟩ with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact shadow_color_contra (c 5) (c 1) (c 4) (c 10)
      (hproper 5 10 (by decide)) (hproper 5 1 (by decide)) (hproper 5 4 (by decide)) h1 h2 h3
  · exact shadow_color_contra (c 6) (c 2) (c 0) (c 10)
      (hproper 6 10 (by decide)) (hproper 6 2 (by decide)) (hproper 6 0 (by decide)) h1 h2 h3
  · exact shadow_color_contra (c 7) (c 3) (c 1) (c 10)
      (hproper 7 10 (by decide)) (hproper 7 3 (by decide)) (hproper 7 1 (by decide)) h1 h2 h3
  · exact shadow_color_contra (c 8) (c 4) (c 2) (c 10)
      (hproper 8 10 (by decide)) (hproper 8 4 (by decide)) (hproper 8 2 (by decide)) h1 h2 h3
  · exact shadow_color_contra (c 9) (c 0) (c 3) (c 10)
      (hproper 9 10 (by decide)) (hproper 9 0 (by decide)) (hproper 9 3 (by decide)) h1 h2 h3

end GraffitiLean.AGF_Grotzsch
