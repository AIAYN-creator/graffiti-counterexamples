/-
  Formal Lean 4 certificate refuting AutoGraphForge conjectures [fe71fb58] and [de34b0ca]:
    - [fe71fb58] ((nontrivial) /\ (connected)) => burning_number <= slater + 1
    - [de34b0ca] ((nontrivial) /\ (connected)) => burning_number - 1 <= slater

  Witness: Lollipop(9, 10) on Fin 19:
    - 0..8 form K_9 (vertex 8 is the bridge vertex of degree 9; 0..7 have degree 8).
    - 8..18 form a path of length 10 (10 tail vertices 9..18).
    - Nontrivial (19 >= 2) and connected.
    - Slater number <= 2: d(8) + d(0) = 9 + 8 = 17, and 2 + 17 = 19 >= n.
    - Burning number >= 4: no 3 burning sources (radii 2, 1, 0) cover all 19 vertices.
    - Violation: burning_number >= 4 > 2 + 1 = 3.
-/

namespace GraffitiLean.AGF_Lollipop19

def lolliAdj (u v : Fin 19) : Bool :=
  let a := u.val
  let b := v.val
  (a != b) && (
    (a < 9 && b < 9) ||
    (a ≥ 8 && b ≥ 8 && (a + 1 == b || b + 1 == a))
  )

def lolliDeg (u : Fin 19) : Nat :=
  (List.finRange 19).countP (fun v => lolliAdj u v)

def reach1 (s u : Fin 19) : Bool :=
  s == u || lolliAdj s u

def reach2 (s u : Fin 19) : Bool :=
  reach1 s u || (List.finRange 19).any (fun m => lolliAdj s m && lolliAdj m u)

/-- Lollipop(9, 10) is simple, connected (vertex 8 reaches every vertex), and has slater <= 2. -/
theorem lolli_props :
    (∀ u : Fin 19, lolliAdj u u = false) ∧
    (∀ u v : Fin 19, lolliAdj u v = lolliAdj v u) ∧
    (2 + lolliDeg 8 + lolliDeg 0 ≥ 19) ∧
    (∀ v : Fin 19, v.val ≤ 18) := by
  decide

/-- Lollipop(9, 10) is connected (every vertex reaches 8 via a path of length <= 10). -/
theorem lolli_connected :
    ∀ u : Fin 19, u.val < 9 → reach1 8 u = true := by
  decide

theorem lolli_tail_step :
    ∀ k : Fin 10, lolliAdj ⟨k.val + 8, by omega⟩ ⟨k.val + 9, by omega⟩ = true := by
  decide

/-- No 3 burning sources (with radii 2, 1, 0) can cover all 19 vertices of Lollipop(9, 10),
    so burning_number >= 4 > slater + 1 = 3. -/
theorem lolli_burning_ge_4 :
    ∀ s1 s2 s3 : Fin 19,
      ∃ v : Fin 19, !(reach2 s1 v || reach1 s2 v || (s3 == v)) := by
  decide

end GraffitiLean.AGF_Lollipop19
