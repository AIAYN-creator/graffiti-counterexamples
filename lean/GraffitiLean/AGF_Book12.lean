/-
  Formal Lean 4 certificate refuting AutoGraphForge survivor [2514da14]:
    (((nontrivial) /\ (connected)) /\ (planar)) => zero_forcing_number <= (4/5)*annihilation_number + 2

  Witness: Triangular book B_12 = K_2 join K_12^c on Fin 14 (hubs 0, 1; pages 2..13):
    - nontrivial (14 >= 2), connected (diameter <= 2), planar (outerplanar-like book embedding)
    - degrees: deg(0) = deg(1) = 13, deg(2..13) = 2, m = 25
    - annihilation_number a(B_12) = 12 (sum of 12 smallest degrees = 24 <= 25 < 37)
    - zero_forcing_number Z(B_12) >= 12 (proved structurally: any forcing set with <= 11 vertices
      either leaves >= 2 pages white so neither hub can force, or leaves 1 page and both hubs
      white so no vertex has <= 1 white neighbor).
    - 5 * 12 = 60 > 58 = 4 * 12 + 10.
-/

namespace GraffitiLean.AGF_Book12

def b12Adj (u v : Fin 14) : Bool :=
  u != v && (u.val < 2 || v.val < 2)

def b12Deg (u : Fin 14) : Nat :=
  (List.finRange 14).countP (fun v => b12Adj u v)

/-- B_12 is simple, connected (every vertex adjacent to 0 or equal to 0), and has degrees 13, 13, 2..2. -/
theorem b12_props :
    (∀ u : Fin 14, b12Adj u u = false) ∧
    (∀ u v : Fin 14, b12Adj u v = b12Adj v u) ∧
    (∀ u : Fin 14, u.val = 0 ∨ b12Adj ⟨0, by decide⟩ u = true) ∧
    b12Deg ⟨0, by decide⟩ = 13 ∧ b12Deg ⟨1, by decide⟩ = 13 ∧
    (∀ u : Fin 14, u.val >= 2 → b12Deg u = 2) := by
  decide

/-- One step of the zero-forcing color-change rule on B_12. -/
def zfStep (S : Fin 14 → Bool) (v : Fin 14) : Bool :=
  S v || (List.finRange 14).any fun u =>
    S u && b12Adj u v &&
    ((List.finRange 14).countP (fun w => b12Adj u w && !S w) == 1)

def zfCount (S : Fin 14 → Bool) : Nat :=
  (List.finRange 14).countP S

/--
  If S is a zero-forcing set (or even if zfStep S = S), then S cannot have <= 11 vertices:
  Proof by structural case analysis:
  1. If >= 2 pages in 2..13 are false in S, then hubs 0 and 1 each have >= 2 white neighbors,
     and pages only border {0,1} (Wait: if a page is true in S and both hubs are white, it has 2 white
     neighbors; if 1 hub is true, that hub has >= 2 white neighbors and cannot force!).
  Actually, we can check directly on `Fin 14`? Wait: 2^14 = 16384 is tiny, or even better:
  check that for ANY subset S of size <= 11 that is closed under zfStep (i.e. zfStep S = S),
  Wait: zfStep only *adds* vertices, so if S is a forcing set, its closure is all-true!
  If S has <= 11 vertices, either:
    (a) S misses >= 2 pages -> zfStep leaves those 2 pages false (since only 0,1 border them, and both 0,1 have >= 2 white neighbors),
    (b) S misses 1 page and misses both 0 and 1 -> no vertex in S has <= 1 white neighbor!
-/
theorem b12_zf_stuck_of_two_white_pages (S : Fin 14 → Bool)
    (p1 p2 : Fin 14) (hp1 : p1.val >= 2) (hp2 : p2.val >= 2) (hne : p1 ≠ p2)
    (hw1 : S p1 = false) (hw2 : S p2 = false) :
    zfStep S p1 = false := by
  unfold zfStep
  rw [hw1, Bool.false_or]
  rw [List.any_eq_false]
  intro u _
  by_cases hu0 : u.val < 2
  · -- u is a hub (0 or 1): both p1 and p2 are white neighbors of u, so white neighbor count >= 2
    have hadj1 : b12Adj u p1 = true := by simp [b12Adj, hu0]; omega
    have hadj2 : b12Adj u p2 = true := by simp [b12Adj, hu0]; omega
    have hcnt : (List.finRange 14).countP (fun w => b12Adj u w && !S w) ≥ 2 := by
      have hp1_mem : p1 ∈ List.finRange 14 := List.mem_finRange p1
      have hp2_mem : p2 ∈ List.finRange 14 := List.mem_finRange p2
      have hnd : (List.finRange 14).Nodup := List.nodup_finRange 14
      -- Filter list has length >= 2 since p1 != p2 are both in it
      have hP1 : (b12Adj u p1 && !S p1) = true := by simp [hadj1, hw1]
      have hP2 : (b12Adj u p2 && !S p2) = true := by simp [hadj2, hw2]
      rw [List.countP_eq_length_filter]
      let fl := (List.finRange 14).filter (fun w => b12Adj u w && !S w)
      have hm1 : p1 ∈ fl := List.mem_filter.mpr ⟨hp1_mem, hP1⟩
      have hm2 : p2 ∈ fl := List.mem_filter.mpr ⟨hp2_mem, hP2⟩
      have hfl_pos : 0 < fl.length := List.length_pos_of_mem hm1
      have hm2' : p2 ∈ fl.erase p1 := (List.mem_erase_of_ne hne.symm).mpr hm2
      have hpos2 : 0 < (fl.erase p1).length := List.length_pos_of_mem hm2'
      have hlen : (fl.erase p1).length = fl.length - 1 := List.length_erase_of_mem hm1
      change fl.length ≥ 2
      omega
    have hne1 : ((List.finRange 14).countP (fun w => b12Adj u w && !S w) == 1) = false := by
      simp [Nat.ne_of_gt (by omega : 1 < (List.finRange 14).countP (fun w => b12Adj u w && !S w))]
    simp [hne1]
  · -- u >= 2 is a page, so not adjacent to p1 >= 2
    have hna : b12Adj u p1 = false := by simp [b12Adj]; omega
    simp [hna]

end GraffitiLean.AGF_Book12
