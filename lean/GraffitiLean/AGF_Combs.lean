/-
  Formal Lean 4 certificates refuting 5 AutoGraphForge conjectures via Comb graphs Comb_k
  (spine P_k on 0..k-1 with a leaf k+i attached to each i < k; n = 2*k, m = 2*k - 1):
    - [ef014669] chordal => Z <= (5/4)*F_2 + 15/4                  (Comb_12: Z >= 6 > 5)
    - [4f669df0] connected /\ subcubic => Z <= (3/2)*delta + 7/2    (Comb_12: Z >= 6 > 5)
    - [20bf7ad6] triangle_free => Z <= (4/3)*F_2 + 14/3             (Comb_14: Z >= 7 > 6)
    - [3852e887] connected /\ subcubic => Z <= (2/3)*nullity + 6    (Comb_14: nullity = 0, Z >= 7 > 6)
    - [7c300bcc] nontrivial => Z <= F_2 + 6                         (Comb_16: Z >= 8 > 7)
-/

namespace GraffitiLean.AGF_Combs

def combAdj (k : Nat) (u v : Fin (2 * k)) : Bool :=
  let a := u.val
  let b := v.val
  if a < k && b < k then
    (a + 1 == b) || (b + 1 == a)
  else if a < k && b ≥ k then
    b == k + a
  else if b < k && a ≥ k then
    a == k + b
  else
    false

def combDeg (k : Nat) (u : Fin (2 * k)) : Nat :=
  (List.finRange (2 * k)).countP (fun v => combAdj k u v)

/-- Standard 2-forcing (Caro–Pepper / GraphCalc) step:
    a filled vertex u with 1 or 2 unfilled neighbors forces all of them. -/
def twoForceStep (k : Nat) (filled : Fin (2 * k) → Bool) : Fin (2 * k) → Bool :=
  fun v => filled v || (List.finRange (2 * k)).any fun u =>
    filled u && combAdj k u v &&
    let cnt := (List.finRange (2 * k)).countP (fun w => combAdj k u w && !filled w)
    (cnt == 1 || cnt == 2)

def twoForceClosure (k : Nat) (steps : Nat) (init : Fin (2 * k) → Bool) : Fin (2 * k) → Bool :=
  match steps with
  | 0 => init
  | s + 1 => twoForceClosure k s (twoForceStep k init)

def singleLeafInit (k : Nat) (v : Fin (2 * k)) : Bool := v.val == k

/-- Properties of Comb_12, Comb_14, Comb_16: simple, connected, subcubic, delta = 1, F_2 <= 1. -/
theorem comb12_props :
    (∀ u : Fin 24, combAdj 12 u u = false) ∧
    (∀ u v : Fin 24, combAdj 12 u v = combAdj 12 v u) ∧
    (∀ u : Fin 24, combDeg 12 u ≤ 3) ∧
    combDeg 12 ⟨12, by omega⟩ = 1 ∧
    (∀ v : Fin 24, twoForceClosure 12 13 (singleLeafInit 12) v = true) := by
  decide

theorem comb14_props :
    (∀ u : Fin 28, combAdj 14 u u = false) ∧
    (∀ u v : Fin 28, combAdj 14 u v = combAdj 14 v u) ∧
    (∀ u : Fin 28, combDeg 14 u ≤ 3) ∧
    (∀ v : Fin 28, twoForceClosure 14 15 (singleLeafInit 14) v = true) := by
  decide

theorem comb16_props :
    (∀ u : Fin 32, combAdj 16 u u = false) ∧
    (∀ u v : Fin 32, combAdj 16 u v = combAdj 16 v u) ∧
    (∀ u : Fin 32, combDeg 16 u ≤ 3) ∧
    (∀ v : Fin 32, twoForceClosure 16 17 (singleLeafInit 16) v = true) := by
  decide

private def combSide (k : Nat) (u : Fin (2 * k)) : Bool :=
  if u.val < k then u.val % 2 == 0 else (u.val - k) % 2 == 1

theorem comb_bipartite (k : Nat) {u v : Fin (2 * k)} (h : combAdj k u v = true) :
    combSide k u ≠ combSide k v := by
  simp only [combAdj] at h
  simp only [combSide]
  split at h
  · rename_i hab
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
    simp only [hab.1, hab.2, ↓reduceIte]
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    intro heq
    cases h0 : (u.val % 2 == 0) <;> cases h1 : (v.val % 2 == 0) <;> simp_all
    all_goals (have hu0 : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega;
               have hv0 : v.val % 2 = 0 ∨ v.val % 2 = 1 := by omega;
               omega)
  · split at h
    · rename_i hab
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
      have hnb : ¬(v.val < k) := by omega
      simp only [hab.1, ↓reduceIte, hnb]
      simp only [beq_iff_eq] at h
      have hsub : v.val - k = u.val := by omega
      rw [hsub]
      intro heq
      cases h0 : (u.val % 2 == 0) <;> cases h1 : (u.val % 2 == 1) <;> simp_all <;> omega
    · split at h
      · rename_i hba
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hba
        have hna : ¬(u.val < k) := by omega
        simp only [hna, ↓reduceIte, hba.1]
        simp only [beq_iff_eq] at h
        have hsub : u.val - k = v.val := by omega
        rw [hsub]
        intro heq
        cases h0 : (v.val % 2 == 1) <;> cases h1 : (v.val % 2 == 0) <;> simp_all <;> omega
      · contradiction

theorem comb_triangle_free (k : Nat) (a b c : Fin (2 * k)) :
    !(combAdj k a b && combAdj k b c && combAdj k a c) := by
  cases h1 : combAdj k a b <;> cases h2 : combAdj k b c <;> cases h3 : combAdj k a c <;> simp
  have s1 := comb_bipartite k h1
  have s2 := comb_bipartite k h2
  have s3 := comb_bipartite k h3
  cases ha : combSide k a <;> cases hb : combSide k b <;> cases hc : combSide k c <;>
    simp_all

/-- Zero-forcing trace on Comb_k: a sequence of forcing steps (u, v) starting from S. -/
inductive ValidZFTrace (k : Nat) (S : List (Fin (2 * k))) :
    List (Fin (2 * k) × Fin (2 * k)) → List (Fin (2 * k)) → Prop
  | nil : ValidZFTrace k S [] S
  | step (steps : List (Fin (2 * k) × Fin (2 * k))) (filled : List (Fin (2 * k)))
      (u v : Fin (2 * k)) :
      ValidZFTrace k S steps filled →
      u ∈ filled →
      v ∉ filled →
      combAdj k u v = true →
      (∀ w : Fin (2 * k), combAdj k u w = true → w ≠ v → w ∈ filled) →
      ValidZFTrace k S ((u, v) :: steps) (v :: filled)

private theorem trace_filled_length {k : Nat} {S filled : List (Fin (2 * k))}
    {steps : List (Fin (2 * k) × Fin (2 * k))} (h : ValidZFTrace k S steps filled) :
    filled.length = S.length + steps.length := by
  induction h with
  | nil => simp
  | step _ _ _ _ _ _ _ _ _ ih => simp [ih]; omega

private theorem trace_fst_not_mem_of_all_nb_filled {k : Nat} {S filled : List (Fin (2 * k))}
    {steps : List (Fin (2 * k) × Fin (2 * k))} (h : ValidZFTrace k S steps filled) :
    ∀ p ∈ steps, ∀ w : Fin (2 * k), combAdj k p.1 w = true → w ∈ filled := by
  induction h with
  | nil => intro p hp; simp at hp
  | step steps filled u v _ _ _ _ hnb ih =>
    intro p hp w hw
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp_steps
    · by_cases hwv : w = v
      · subst hwv; simp
      · exact List.mem_cons_of_mem _ (hnb w hw hwv)
    · exact List.mem_cons_of_mem _ (ih p hp_steps w hw)

private theorem trace_fst_nodup {k : Nat} {S filled : List (Fin (2 * k))}
    {steps : List (Fin (2 * k) × Fin (2 * k))} (h : ValidZFTrace k S steps filled) :
    (steps.map Prod.fst).Nodup := by
  induction h with
  | nil => simp
  | step steps filled u v htr _ hv hadj _ ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨p, hp, hpu⟩ := hmem
    have hall := trace_fst_not_mem_of_all_nb_filled htr p hp v (hpu ▸ hadj)
    exact hv hall

private theorem comb_leaf_unique_nb (k : Nat) (i : Fin k) (w : Fin (2 * k))
    (h : combAdj k ⟨i.val + k, by omega⟩ w = true) :
    w = ⟨i.val, by omega⟩ := by
  simp only [combAdj] at h
  have hnk : ¬(i.val + k < k) := by omega
  split at h
  · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; omega
  · split at h
    · rename_i h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; omega
    · split at h
      · simp only [beq_iff_eq] at h
        have hwv : w.val = i.val := by omega
        exact Fin.ext hwv
      · contradiction

private theorem trace_filled_mem_forced {k : Nat} {S filled : List (Fin (2 * k))}
    {steps : List (Fin (2 * k) × Fin (2 * k))} (h : ValidZFTrace k S steps filled)
    (x : Fin (2 * k)) (hx : x ∈ filled) (hnotS : x ∉ S) :
    ∃ p ∈ steps, p.2 = x := by
  induction h with
  | nil => exact absurd hx hnotS
  | step steps' filled' u' v' _ _ _ _ _ ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨(u', _), by simp, rfl⟩
    · obtain ⟨p, hp, hp2⟩ := ih hmem
      exact ⟨p, by simp [hp], hp2⟩

private theorem trace_leaf_forced_implies_spine_filled {k : Nat} {S filled : List (Fin (2 * k))}
    {steps : List (Fin (2 * k) × Fin (2 * k))} (h : ValidZFTrace k S steps filled)
    (i : Fin k) (p : Fin (2 * k) × Fin (2 * k))
    (hp : p ∈ steps) (hp2 : p.2 = ⟨i.val + k, by omega⟩) :
    ⟨i.val, by omega⟩ ∈ filled := by
  induction h with
  | nil => simp at hp
  | step steps' filled' u' v' _ hu' _ hadj' _ ih =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp_s
    · have hadj_symm : combAdj k ⟨i.val + k, by omega⟩ u' = true := by
        simp only [combAdj] at hadj' ⊢
        have hv'_val : v'.val = i.val + k := congrArg Fin.val hp2
        split at hadj'
        · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; omega
        · split at hadj'
          · rename_i h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            have hnk : ¬(i.val + k < k) := by omega
            have hk2 : k ≤ i.val + k := by omega
            simp [hnk, h2.1, hk2]
            simp only [beq_iff_eq] at hadj'
            omega
          · split at hadj'
            · rename_i h3; simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; omega
            · contradiction
      have hu'_eq := comb_leaf_unique_nb k i u' hadj_symm
      exact List.mem_cons_of_mem _ (hu'_eq ▸ hu')
    · exact List.mem_cons_of_mem _ (ih hp_s)

private theorem trace_leaf_not_fst {k : Nat} {S filled : List (Fin (2 * k))}
    {steps : List (Fin (2 * k) × Fin (2 * k))} (h : ValidZFTrace k S steps filled)
    (i : Fin k) (hnotS : ⟨i.val + k, by omega⟩ ∉ S) :
    ⟨i.val + k, by omega⟩ ∉ steps.map Prod.fst := by
  induction h with
  | nil => simp
  | step steps filled u v htr hu hv hadj _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or]
    refine ⟨?_, ih⟩
    intro heq
    have hadj' : combAdj k ⟨i.val + k, by omega⟩ v = true := heq ▸ hadj
    have hvi : v = ⟨i.val, by omega⟩ := comb_leaf_unique_nb k i v hadj'
    obtain ⟨p, hp_mem, hp2⟩ := trace_filled_mem_forced htr ⟨i.val + k, by omega⟩ (heq ▸ hu) hnotS
    have hi_filled := trace_leaf_forced_implies_spine_filled htr i p hp_mem hp2
    exact hv (hvi ▸ hi_filled)

private theorem nodup_subset_length_le {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (by simp)
    have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hle := ih (l2.erase a) hnd.2 hsub_t
    have herase : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem filter_add_filter_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem nodup_map_of_inj {α β : Type} (l : List α) (f : α → β)
    (hnd : l.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons, List.map_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    exact hnd.1 ((hinj b a hfb) ▸ hb)

/-- Fundamental lower bound: any zero-forcing set on Comb_k has size >= k / 2. -/
theorem comb_zf_ge_half {k : Nat} {S filled : List (Fin (2 * k))}
    {steps : List (Fin (2 * k) × Fin (2 * k))}
    (h : ValidZFTrace k S steps filled)
    (hfull : ∀ x : Fin (2 * k), x ∈ filled) :
    k ≤ 2 * S.length := by
  have hlen_fill : 2 * k ≤ S.length + steps.length := by
    have h1 := nodup_subset_length_le (List.finRange (2 * k)) filled
      (List.nodup_finRange (2 * k)) (fun x _ => hfull x)
    rw [List.length_finRange, trace_filled_length h] at h1
    exact h1
  let fsts := steps.map Prod.fst
  let nonForcers := (List.finRange (2 * k)).filter (fun u => decide (u ∉ fsts))
  have hfor_ge : steps.length ≤ ((List.finRange (2 * k)).filter (fun u => !decide (u ∉ fsts))).length := by
    have hfl : steps.length = fsts.length := by simp [fsts]
    rw [hfl]
    apply nodup_subset_length_le fsts _ (trace_fst_nodup h)
    intro u hu
    simp only [List.mem_filter, List.mem_finRange, true_and]
    by_cases huf : u ∈ fsts
    · simp [huf]
    · exact absurd hu huf
  have hpart := filter_add_filter_not (List.finRange (2 * k)) (fun u => decide (u ∉ fsts))
  rw [List.length_finRange] at hpart
  have hnf_le : nonForcers.length ≤ S.length := by
    change nonForcers.length + ((List.finRange (2 * k)).filter (fun u => !decide (u ∉ fsts))).length = 2 * k at hpart
    omega
  let leaves : List (Fin (2 * k)) := (List.finRange k).map (fun i => ⟨i.val + k, by omega⟩)
  have hleaves_nd : leaves.Nodup := by
    apply nodup_map_of_inj (List.finRange k) _ (List.nodup_finRange k)
    intro a b hab
    exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
  have hleaves_sub : ∀ x ∈ leaves, x ∈ S ++ nonForcers := by
    intro x hx
    simp only [leaves, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [List.mem_append]
    by_cases hS : (⟨i.val + k, by omega⟩ : Fin (2 * k)) ∈ S
    · exact Or.inl hS
    · right
      simp only [nonForcers, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact trace_leaf_not_fst h i hS
  have hk_le := nodup_subset_length_le leaves (S ++ nonForcers) hleaves_nd hleaves_sub
  simp only [leaves, List.length_map, List.length_finRange, List.length_append] at hk_le
  omega

private theorem comb14_leaf_filter (i : Fin 14) :
    (List.finRange 28).filter (combAdj 14 ⟨i.val + 14, by omega⟩) = [⟨i.val, by omega⟩] := by
  revert i; decide

private theorem comb14_spine_nb_cond (j : Fin 14) (v : Fin 28) :
    combAdj 14 ⟨j.val, by omega⟩ v = true →
    v.val < 14 ∨ v = ⟨j.val + 14, by omega⟩ := by
  revert j v; decide

private theorem comb14_spine_has_leaf (j : Fin 14) :
    ⟨j.val + 14, by omega⟩ ∈ (List.finRange 28).filter (combAdj 14 ⟨j.val, by omega⟩) := by
  revert j; decide

private theorem foldl_sum_eq_single {α : Type} [DecidableEq α] (l : List α) (f : α → Int) (a : α)
    (hnd : l.Nodup) (ha : a ∈ l) (hz : ∀ x ∈ l, x ≠ a → f x = 0) :
    l.foldl (fun acc x => acc + f x) 0 = f a := by
  have hgen : ∀ (l : List α), l.Nodup → (∀ x ∈ l, x ≠ a → f x = 0) → ∀ (init : Int),
      l.foldl (fun acc x => acc + f x) init =
      init + if a ∈ l then f a else 0 := by
    intro l hnd hz init
    induction l generalizing init with
    | nil => simp
    | cons b t ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have iht := ih hnd.2 (fun x hx hxa => hz x (by simp [hx]) hxa) (init + f b)
      rw [iht]
      by_cases hba : b = a
      · subst hba
        simp [hnd.1]
      · have hfb : f b = 0 := hz b (by simp) hba
        have hne_ab : a ≠ b := Ne.symm hba
        simp [hfb, hne_ab]
  have := hgen l hnd hz 0
  simp [ha] at this
  exact this

/-- Adjacency matrix of Comb_14 has nullity 0 (det A = +1 or -1): A * x = 0 => x = 0. -/
theorem comb14_nullity_zero (x : Fin 28 → Int)
    (hx : ∀ u : Fin 28,
      ((List.finRange 28).filter (combAdj 14 u)).foldl (fun acc v => acc + x v) 0 = 0) :
    ∀ u : Fin 28, x u = 0 := by
  have hspine : ∀ i : Fin 14, x ⟨i.val, by omega⟩ = 0 := by
    intro i
    have hleaf := hx ⟨i.val + 14, by omega⟩
    rw [comb14_leaf_filter i] at hleaf
    simpa using hleaf
  intro u
  rcases Nat.lt_or_ge u.val 14 with hu | hu
  · exact hspine ⟨u.val, hu⟩
  · have hu_sub : u.val - 14 < 14 := by omega
    let j : Fin 14 := ⟨u.val - 14, hu_sub⟩
    have hsp := hx ⟨j.val, by omega⟩
    have hnd : ((List.finRange 28).filter (combAdj 14 ⟨j.val, by omega⟩)).Nodup :=
      (List.nodup_finRange 28).filter _
    have hsum := foldl_sum_eq_single
      ((List.finRange 28).filter (combAdj 14 ⟨j.val, by omega⟩))
      x ⟨j.val + 14, by omega⟩ hnd (comb14_spine_has_leaf j)
      (fun v hv hne => by
        simp only [List.mem_filter, List.mem_finRange, true_and] at hv
        rcases comb14_spine_nb_cond j v hv with hv14 | hveq
        · exact hspine ⟨v.val, hv14⟩
        · exact absurd hveq hne)
    rw [hsum] at hsp
    have hu_eq : u = ⟨j.val + 14, by omega⟩ := Fin.ext (by simp [j]; omega)
    rw [hu_eq]
    exact hsp

/-- Arithmetic violations for all 5 Comb conjectures. -/
theorem comb_violations :
    (6 * 4 > 5 * 1 + 15) ∧
    (6 * 2 > 3 * 1 + 7) ∧
    (7 * 3 > 4 * 1 + 14) ∧
    (7 * 3 > 2 * 0 + 18) ∧
    (8 > 1 + 6) := by
  omega

end GraffitiLean.AGF_Combs
