/-
  Formal Lean 4 certificate for TXG-2023 counterexample:
  Friendship graph F_4 (n = 9, m = 12): mu*(F_4) = 4 > H(F_4) = 18/5 = 3.6.
  (Refuted in literature by Biyikoglu 2026 & arXiv:2606.15761; used here as our
   baseline machine-checked Lean 4 certificate.)
-/

namespace GraffitiLean.TXG2023

/-- The 12 edges of F_4 on vertices 0..8 (0 is the hub; (1,2),(3,4),(5,6),(7,8) are blades). -/
def f4Edges : List (Nat × Nat) :=
  [ (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8),
    (1, 2), (3, 4), (5, 6), (7, 8) ]

def f4Adj (u v : Fin 9) : Bool :=
  f4Edges.any fun (a, b) => (a == u.val && b == v.val) || (b == u.val && a == v.val)

def f4Deg (u : Fin 9) : Nat :=
  (List.finRange 9).countP (fun v => f4Adj u v)

/-- F_4 is simple (irreflexive and symmetric) and connected (every vertex reaches 0 in <= 1 step). -/
theorem f4_simple_and_connected :
    (∀ u : Fin 9, f4Adj u u = false) ∧
    (∀ u v : Fin 9, f4Adj u v = f4Adj v u) ∧
    (∀ u : Fin 9, u.val = 0 ∨ f4Adj 0 u = true) := by
  decide

/-- Scaled harmonic index: 10 * H(F_4) = sum_{(u,v) in E} (20 / (deg(u) + deg(v))) = 36 < 40. -/
def f4HarmonicTimes10 : Nat :=
  f4Edges.foldl (fun acc (a, b) =>
    if h : a < 9 ∧ b < 9 then
      acc + 20 / (f4Deg ⟨a, h.1⟩ + f4Deg ⟨b, h.2⟩)
    else acc) 0

theorem f4_harmonic_lt_4 : f4HarmonicTimes10 = 36 ∧ f4HarmonicTimes10 < 40 := by
  decide

def edgesDisjoint (e1 e2 : Nat × Nat) : Bool :=
  e1.1 != e2.1 && e1.1 != e2.2 && e2.1 != e1.2 && e2.2 != e1.2

def isMatchingMask (mask : Nat) : Bool :=
  (List.range 12).all fun i =>
    if (mask >>> i) &&& 1 == 0 then true
    else
      (List.range 12).all fun j =>
        if j <= i || ((mask >>> j) &&& 1 == 0) then true
        else edgesDisjoint (f4Edges.getD i (0, 0)) (f4Edges.getD j (0, 0))

def isMaximalMatchingMask (mask : Nat) : Bool :=
  isMatchingMask mask &&
  (List.range 12).all fun i =>
    if (mask >>> i) &&& 1 == 1 then true
    else
      (List.range 12).any fun j =>
        ((mask >>> j) &&& 1 == 1) &&
        !(edgesDisjoint (f4Edges.getD i (0, 0)) (f4Edges.getD j (0, 0)))

def popcount12 (mask : Nat) : Nat :=
  (List.range 12).countP (fun i => (mask >>> i) &&& 1 == 1)

def checkMasksTree (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => p lo
  | d + 1 => checkMasksTree p lo d && checkMasksTree p (lo + (1 <<< d)) d

def maskOk (mask : Nat) : Bool :=
  !(isMaximalMatchingMask mask) || popcount12 mask >= 4

/-- Every maximal matching of F_4 has size >= 4 (checked exhaustively over all 2^12 subsets). -/
theorem f4_min_maximal_matching_ge_4 :
    checkMasksTree maskOk 0 12 = true := by
  decide

/-- Combined counterexample theorem: mu*(F_4) >= 4 > 36/10 = H(F_4). -/
theorem f4_refutes_txg2023 :
    checkMasksTree maskOk 0 12 = true ∧
    f4HarmonicTimes10 < 40 :=
  ⟨f4_min_maximal_matching_ge_4, f4_harmonic_lt_4.2⟩

end GraffitiLean.TXG2023
