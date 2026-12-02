/-
TxgCert.Encoding — certified bridge "LRAT-UNSAT of a CNF => every independent dominating set has > K vertices".
-/
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat Std.Tactic.BVDecide

namespace TxgCert

/-! ## Graph semantics -/

def Adj (E : List (Nat × Nat)) (u v : Nat) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

def IsIndep (E : List (Nat × Nat)) (a : Nat → Bool) : Prop :=
  ∀ u v, Adj E u v → ¬ (a u = true ∧ a v = true)

def IsDom (n : Nat) (E : List (Nat × Nat)) (a : Nat → Bool) : Prop :=
  ∀ v, v < n → a v = true ∨ ∃ u, Adj E u v ∧ a u = true

def pc (a : Nat → Bool) (i : Nat) : Nat := (List.range i).countP (fun v => a v)

def card (n : Nat) (a : Nat → Bool) : Nat := pc a n

theorem pc_succ (a : Nat → Bool) (i : Nat) : pc a (i + 1) = pc a i + (if a i then 1 else 0) := by
  simp [pc, List.range_succ, List.countP_append]

/-! ## The encoding -/

def nbrs (E : List (Nat × Nat)) (v : Nat) : List Nat :=
  E.filterMap fun e => if e.1 = v then some e.2 else if e.2 = v then some e.1 else none

theorem mem_nbrs_of_adj {E : List (Nat × Nat)} {u v : Nat} (h : Adj E u v) : u ∈ nbrs E v := by
  unfold nbrs
  rw [List.mem_filterMap]
  rcases h with h | h
  · refine ⟨(u, v), h, ?_⟩
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  · exact ⟨(v, u), h, by simp⟩

def sv (n K i j : Nat) : Nat := n + (i * (K + 1) + (j - 1))

def indepCls (E : List (Nat × Nat)) : List (List (Literal Nat)) :=
  E.map fun e => [(e.1, false), (e.2, false)]

def domCls (n : Nat) (E : List (Nat × Nat)) : List (List (Literal Nat)) :=
  (List.range n).map fun v => (v, true) :: (nbrs E v).map fun u => (u, true)

def cntCls (n K : Nat) : List (List (Literal Nat)) :=
  (List.range n).flatMap fun i =>
    [(i, false), (sv n K i 1, true)] ::
    ((List.range (K + 1)).flatMap fun j' =>
      (if i = 0 then [] else [[(sv n K (i - 1) (j' + 1), false), (sv n K i (j' + 1), true)]]) ++
      (if i = 0 ∨ j' = 0 then [] else
        [[(i, false), (sv n K (i - 1) j', false), (sv n K i (j' + 1), true)]]))

def finalCls (n K : Nat) : List (List (Literal Nat)) :=
  if n = 0 then [] else [[(sv n K (n - 1) (K + 1), false)]]

def clauseList (n : Nat) (E : List (Nat × Nat)) (K : Nat) : List (List (Literal Nat)) :=
  indepCls E ++ domCls n E ++ cntCls n K ++ finalCls n K

def encode (n : Nat) (E : List (Nat × Nat)) (K : Nat) : CNF Nat :=
  ⟨((clauseList n E K).map CNF.Clause.ofLiterals).toArray⟩

/-! ## Fidelity: a small IDS gives a model of `encode` -/

def ext (n K : Nat) (a : Nat → Bool) (x : Nat) : Bool :=
  if x < n then a x else decide ((x - n) % (K + 1) + 1 ≤ pc a ((x - n) / (K + 1) + 1))

theorem ext_vertex {n K : Nat} {a : Nat → Bool} {v : Nat} (h : v < n) : ext n K a v = a v := by
  simp [ext, h]

theorem ext_sv {n K : Nat} {a : Nat → Bool} {i j : Nat} (hj1 : 1 ≤ j) (hj2 : j ≤ K + 1) :
    ext n K a (sv n K i j) = decide (j ≤ pc a (i + 1)) := by
  have hlt : j - 1 < K + 1 := by omega
  have hdiv : (i * (K + 1) + (j - 1)) / (K + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (i * (K + 1) + (j - 1)) % (K + 1) = j - 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hge : ¬ (n + (i * (K + 1) + (j - 1)) < n) := by omega
  simp only [ext, sv, hge, ite_false, Nat.add_sub_cancel_left, hdiv, hmod]
  congr 1
  apply propext; constructor <;> intro h <;> omega

theorem clause_eval_ofLiterals (f : Nat → Bool) (l : List (Literal Nat)) :
    (CNF.Clause.ofLiterals l).eval f = l.any (fun p => f p.1 == p.2) := by
  simp [CNF.Clause.eval, CNF.Clause.literals_ofLiterals]

theorem encode_eval (f : Nat → Bool) (n : Nat) (E : List (Nat × Nat)) (K : Nat) :
    (encode n E K).eval f = true ↔ ∀ c ∈ clauseList n E K, c.any (fun p => f p.1 == p.2) = true := by
  simp [encode, CNF.eval, clause_eval_ofLiterals]

theorem encode_sat_of_small_ids {n K : Nat} {E : List (Nat × Nat)}
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (a : Nat → Bool)
    (hI : IsIndep E a) (hD : IsDom n E a) (hc : card n a ≤ K) :
    (encode n E K).eval (ext n K a) = true := by
  rw [encode_eval]
  intro c hc'
  simp only [clauseList, List.mem_append] at hc'
  rcases hc' with ((hcI | hcD) | hcC) | hcF
  · simp only [indepCls, List.mem_map] at hcI
    obtain ⟨e, he, rfl⟩ := hcI
    obtain ⟨h1, h2⟩ := hwf e he
    have hnot := hI e.1 e.2 (Or.inl (by simpa using he))
    simp only [List.any_cons, List.any_nil, ext_vertex h1, ext_vertex h2]
    cases h : a e.1 <;> cases h' : a e.2 <;> simp_all
  · simp only [domCls, List.mem_map, List.mem_range] at hcD
    obtain ⟨v, hv, rfl⟩ := hcD
    rcases hD v hv with hav | ⟨u, hadj, hau⟩
    · simp [ext_vertex hv, hav]
    · have hu : u ∈ nbrs E v := mem_nbrs_of_adj hadj
      have hun : u < n := by
        rcases hadj with h | h
        · exact (hwf _ h).1
        · exact (hwf _ h).2
      simp only [List.any_cons, List.any_map, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨u, hu, by simp [Function.comp, ext_vertex hun, hau]⟩
  · simp only [cntCls, List.mem_flatMap, List.mem_range] at hcC
    obtain ⟨i, hi, hcC⟩ := hcC
    simp only [List.mem_cons] at hcC
    rcases hcC with rfl | hcC
    · have h1 := ext_sv (n := n) (K := K) (a := a) (i := i) (j := 1) (by omega) (by omega)
      simp only [List.any_cons, List.any_nil, ext_vertex hi, h1, pc_succ]
      cases h : a i <;> simp
    · simp only [List.mem_flatMap, List.mem_range, List.mem_append] at hcC
      obtain ⟨j', hj', hcC⟩ := hcC
      rcases hcC with hcC | hcC
      · by_cases hi0 : i = 0
        · simp [hi0] at hcC
        · simp only [hi0, ite_false, List.mem_cons, List.mem_nil_iff, or_false] at hcC
          subst hcC
          have hi1 : i - 1 + 1 = i := by omega
          simp only [List.any_cons, List.any_nil, ext_sv (by omega : 1 ≤ j' + 1) (by omega : j' + 1 ≤ K + 1), hi1, pc_succ]
          by_cases hle : j' + 1 ≤ pc a i
          · have : j' + 1 ≤ pc a i + (if a i then 1 else 0) := by split <;> omega
            simp [this]
          · simp [hle]
      · by_cases hij : i = 0 ∨ j' = 0
        · simp [hij] at hcC
        · simp only [hij, ite_false, List.mem_cons, List.mem_nil_iff, or_false] at hcC
          subst hcC
          have hi1 : i - 1 + 1 = i := by omega
          simp only [List.any_cons, List.any_nil, ext_vertex hi,
            ext_sv (by omega : 1 ≤ j') (by omega : j' ≤ K + 1),
            ext_sv (by omega : 1 ≤ j' + 1) (by omega : j' + 1 ≤ K + 1), hi1, pc_succ]
          cases h : a i
          · simp
          · by_cases hle : j' ≤ pc a i
            · have : j' + 1 ≤ pc a i + 1 := by omega
              simp [this]
            · simp [hle]
  · unfold finalCls at hcF
    by_cases hn : n = 0
    · simp [hn] at hcF
    · simp only [hn, ite_false, List.mem_cons, List.mem_nil_iff, or_false] at hcF
      subst hcF
      have hn1 : n - 1 + 1 = n := by omega
      simp only [List.any_cons, List.any_nil, ext_sv (by omega : 1 ≤ K + 1) (Nat.le_refl _), hn1]
      have : ¬ (K + 1 ≤ pc a n) := by unfold card at hc; omega
      simp [this]

theorem ids_card_gt_of_unsat {n K : Nat} {E : List (Nat × Nat)}
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hU : (encode n E K).Unsat) :
    ∀ a : Nat → Bool, IsIndep E a → IsDom n E a → K < card n a := by
  intro a hI hD
  refine Nat.lt_of_not_le fun hc => ?_
  have h := encode_sat_of_small_ids hwf a hI hD hc
  rw [hU (ext n K a)] at h
  exact Bool.false_ne_true h

/-! ## LRAT certificate checking -/

def checkCert (cnf : CNF Nat) (cert : String) : Bool :=
  match LRAT.parseLRATProof cert.toUTF8 with
  | .ok proof => LRAT.check proof cnf
  | .error _ => false

theorem unsat_of_checkCert {cnf : CNF Nat} {cert : String} (h : checkCert cnf cert = true) : cnf.Unsat := by
  unfold checkCert at h
  split at h
  · exact LRAT.check_sound _ _ h
  · exact absurd h Bool.false_ne_true

/-! ## Decidable graph checks -/

def wfB (n : Nat) (E : List (Nat × Nat)) : Bool := E.all fun e => decide (e.1 < n) && decide (e.2 < n)

theorem wf_of_wfB {n : Nat} {E : List (Nat × Nat)} (h : wfB n E = true) : ∀ e ∈ E, e.1 < n ∧ e.2 < n := by
  intro e he
  have := List.all_eq_true.mp h e he
  simpa using this

def isMaximalMatchingB (E M : List (Nat × Nat)) : Bool :=
  let touches (f e : Nat × Nat) : Bool := f.1 == e.1 || f.1 == e.2 || f.2 == e.1 || f.2 == e.2
  M.all (fun f => E.contains f) &&
  (M.flatMap fun f => [f.1, f.2]).Nodup &&
  E.all (fun e => M.any (fun f => touches f e))

def isSimpleRegularB (n r : Nat) (E : List (Nat × Nat)) : Bool :=
  E.all (fun e => e.1 != e.2) &&
  (E.map fun e => (min e.1 e.2, max e.1 e.2)).Nodup &&
  (List.range n).all fun v => (nbrs E v).length == r

end TxgCert
