/-
  Formal Lean 4 certificate refuting AutoGraphForge conjecture [c6657d7f]:
    (((nontrivial) /\ (K_4_free)) /\ (claw_free)) =>
      diameter <= (43/15) * slater + 4/15

  Witness: Path graph P_30 on Fin 30:
    - Nontrivial (30 >= 2), K_4-free (even triangle-free), claw-free (all degrees <= 2).
    - Slater number <= 10: vertices 1..10 each have degree 2, so 10 + 10*2 = 30 >= 30.
    - Diameter >= 29: every edge changes vertex index by +1 or -1, so any path from 0 to 29
      has length >= 29.
    - Violation: 29 > (43/15)*10 + 4/15 = 434/15.
-/

namespace GraffitiLean.AGF_P30

def p30Adj (u v : Fin 30) : Bool :=
  (u.val + 1 == v.val) || (v.val + 1 == u.val)

def p30Deg (u : Fin 30) : Nat :=
  (List.finRange 30).countP (fun v => p30Adj u v)

/-- P_30 is simple, triangle-free (hence K_4-free), claw-free (deg <= 2), and has slater <= 10. -/
theorem p30_props :
    (∀ u : Fin 30, p30Adj u u = false) ∧
    (∀ u v : Fin 30, p30Adj u v = p30Adj v u) ∧
    (∀ u : Fin 30, p30Deg u ≤ 2) ∧
    (10 + ((List.finRange 10).map (fun i => p30Deg ⟨i.val + 1, by omega⟩)).sum ≥ 30) ∧
    (∀ a b c : Fin 30, !(p30Adj a b && p30Adj b c && p30Adj a c)) := by
  decide

private theorem p30_step_bound {u v : Fin 30} (h : p30Adj u v = true) :
    v.val ≤ u.val + 1 := by
  simp only [p30Adj, Bool.or_eq_true, beq_iff_eq] at h
  omega

/-- Any path of length k in P_30 starting at 0 reaches only vertices <= k. -/
theorem p30_path_bound (k : Nat) (p : Nat → Fin 30) (h0 : p 0 = 0)
    (hstep : ∀ i < k, p30Adj (p i) (p (i + 1)) = true) :
    (p k).val ≤ k := by
  induction k with
  | zero => simp [h0]
  | succ m ih =>
    have hm : (p m).val ≤ m := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hsm : (p (m + 1)).val ≤ (p m).val + 1 := p30_step_bound (hstep m (Nat.lt_succ_self m))
    omega

/-- Diameter(P_30) >= 29 (no path of length < 29 connects 0 to 29), refuting c6657d7f. -/
theorem refutes_c6657d7f (k : Nat) (p : Nat → Fin 30) (h0 : p 0 = 0) (hk : p k = 29)
    (hstep : ∀ i < k, p30Adj (p i) (p (i + 1)) = true) :
    k ≥ 29 ∧ 29 * 15 > 43 * 10 + 4 := by
  have h1 := p30_path_bound k p h0 hstep
  rw [hk] at h1
  have h29 : (29 : Fin 30).val = 29 := rfl
  exact ⟨by omega, by omega⟩

end GraffitiLean.AGF_P30
