/-
  Formal Lean 4 certificate refuting AutoGraphForge survivor [3d7c8845]:
    (((nontrivial) /\ (claw_free)) /\ (subcubic)) => vertex_clique_cover_number <= (4/3)*residue + 1

  Witness: Path graph P_37 on Fin 37:
    - nontrivial (37 >= 2), subcubic (all degrees <= 2 <= 3), claw-free (deg <= 2 => no K_{1,3})
    - triangle-free => every clique has size <= 2 => theta(P_37) >= 19
    - Havel-Hakimi residue R(P_37) = 13 (computed and verified by decide)
    - 3 * 19 = 57 > 55 = 4 * 13 + 3.
-/

namespace GraffitiLean.AGF_P37

def p37Adj (u v : Fin 37) : Bool :=
  (u.val + 1 == v.val) || (v.val + 1 == u.val)

def p37Deg (u : Fin 37) : Nat :=
  (List.finRange 37).countP (fun v => p37Adj u v)

/-- P_37 is simple, subcubic (deg <= 2 => also claw-free), and triangle-free. -/
theorem p37_props :
    (∀ u : Fin 37, p37Adj u u = false) ∧
    (∀ u v : Fin 37, p37Adj u v = p37Adj v u) ∧
    (∀ u : Fin 37, p37Deg u ≤ 2) ∧
    (∀ a b c : Fin 37, !(p37Adj a b && p37Adj b c && p37Adj a c)) := by
  decide

/-- Insertion sort descending for Nat lists. -/
def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x >= y then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def hhStep (xs : List Nat) : List Nat :=
  match sortDesc xs with
  | [] => []
  | d :: rest =>
    let updated := (List.range rest.length).map fun i =>
      let val := rest.getD i 0
      if i < d then val - 1 else val
    sortDesc updated

def hhLoop : Nat → List Nat → List Nat
  | 0, xs => xs
  | fuel + 1, xs =>
    match sortDesc xs with
    | [] => []
    | d :: _ => if d == 0 then sortDesc xs else hhLoop fuel (hhStep xs)

def p37Degs : List Nat := (List.finRange 37).map p37Deg

/-- Havel-Hakimi residue of P_37 is 13. -/
theorem p37_residue_13 : (hhLoop 40 p37Degs).length = 13 := by
  decide

theorem p37_clique_le_2 (C : List (Fin 37))
    (hcl : C.Pairwise (fun u v => p37Adj u v = true)) : C.length ≤ 2 := by
  match C with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | a :: b :: c :: _ =>
    exfalso
    have hab : p37Adj a b = true := (List.pairwise_cons.mp hcl).1 b (by simp)
    have hac : p37Adj a c = true := (List.pairwise_cons.mp hcl).1 c (by simp)
    have hbc : p37Adj b c = true := (List.pairwise_cons.mp (List.pairwise_cons.mp hcl).2).1 c (by simp)
    have htri := p37_props.2.2.2 a b c
    simp [hab, hac, hbc] at htri

/-- Every clique cover of P_37 has >= 19 cliques, and 3 * 19 > 4 * 13 + 3. -/
theorem p37_clique_cover_ge_19 (Cs : List (List (Fin 37)))
    (hcl : ∀ C ∈ Cs, C.Pairwise (fun u v => p37Adj u v = true))
    (hcov : ∀ v : Fin 37, ∃ C ∈ Cs, v ∈ C) : Cs.length ≥ 19 := by
  have hsum : (Cs.map List.length).sum ≥ 37 := by
    have hsub : ∀ v ∈ List.finRange 37, v ∈ Cs.flatten := by
      intro v _
      obtain ⟨C, hC, hv⟩ := hcov v
      exact List.mem_flatten.mpr ⟨C, hC, hv⟩
    have hlen_le : (List.finRange 37).length ≤ (Cs.flatten).length := by
      have hnd_fin : (List.finRange 37).Nodup := List.nodup_finRange 37
      clear hcl hcov
      have : ∀ (w S : List (Fin 37)), w.Nodup → (∀ x ∈ w, x ∈ S) → w.length ≤ S.length := by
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
      exact this (List.finRange 37) Cs.flatten hnd_fin hsub
    have hfr : (List.finRange 37).length = 37 := List.length_finRange
    rw [List.length_flatten] at hlen_le
    omega
  have hbound : ∀ (L : List (List (Fin 37))),
      (∀ C ∈ L, C.Pairwise (fun u v => p37Adj u v = true)) →
      (L.map List.length).sum ≤ 2 * L.length := by
    intro L
    induction L with
    | nil => intros; simp
    | cons C Cs' ih =>
      intro hclL
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hC_le := p37_clique_le_2 C (hclL C (by simp))
      have ih' := ih (fun X hX => hclL X (by simp [hX]))
      omega
  have hb := hbound Cs hcl
  omega

end GraffitiLean.AGF_P37
