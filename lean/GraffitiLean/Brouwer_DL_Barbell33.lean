/-
  Formal Lean 4 certificate refuting the Distance-Laplacian Brouwer Conjecture
  (Zhou, Wang & Chai 2025; Silin Huang arXiv:2606.06945 Oct 2026) in BOTH remaining
  diameter-3 regimes (r <= 3 AND minimum degree delta >= 2):
    sum_{i=1}^r partial_i^L(G) <= W(G) + C(r+2, 3)

  Witness: Barbell K_3 - K_3 on Fin 6 (two triangles {0,1,2} and {3,4,5} joined by bridge (0,3)):
    - simple, connected, diameter = 3, min degree delta = 2, W(G) = 27
    - bound at r = 3 is W(G) + C(5,3) = 37
    - Three pairwise orthogonal nonzero integer vectors b0, b1, b2 have exact
      Rayleigh quotient sum = 580/38 + 11 + 11 = 37 + 5/19 > 37.
      By Ky Fan's variational principle, sum_{i=1}^3 partial_i^L >= 37 + 5/19 > 37.
-/

namespace GraffitiLean.Brouwer_DL_Barbell33

def bbEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (3, 4), (3, 5), (4, 5)]

def bbAdj (u v : Fin 6) : Bool :=
  bbEdges.any fun (a, b) => (a == u.val && b == v.val) || (b == u.val && a == v.val)

def bbDeg (u : Fin 6) : Nat :=
  (List.finRange 6).countP (fun v => bbAdj u v)

/-- Barbell K3-K3 is simple and has minimum degree >= 2. -/
theorem bb_simple_and_min_deg_2 :
    (∀ u : Fin 6, bbAdj u u = false) ∧
    (∀ u v : Fin 6, bbAdj u v = bbAdj v u) ∧
    (∀ u : Fin 6, bbDeg u >= 2) := by
  decide

def stepDist (d : Fin 6 → Fin 6 → Nat) (u v : Fin 6) : Nat :=
  (List.finRange 6).foldl (fun acc w => min acc (d u w + d w v)) (d u v)

def initDist (u v : Fin 6) : Nat :=
  if u == v then 0 else if bbAdj u v then 1 else 100

def bbDist : Fin 6 → Fin 6 → Nat :=
  let d1 := stepDist initDist
  let d2 := stepDist d1
  stepDist d2

/-- Connected and diameter <= 3. -/
theorem bb_diameter_le_3 : ∀ u v : Fin 6, bbDist u v ≤ 3 := by
  decide

def bbTrans (u : Fin 6) : Nat :=
  (List.finRange 6).foldl (fun acc v => acc + bbDist u v) 0

def bbTwoW : Nat :=
  (List.finRange 6).foldl (fun acc u => acc + bbTrans u) 0

/-- 2 * W(G) = 54, so W(G) = 27. -/
theorem bb_wiener_27 : bbTwoW = 54 := by
  decide

def dlEntry (u v : Fin 6) : Int :=
  if u == v then (bbTrans u : Int) else -(bbDist u v : Int)

def dotVec (x y : Fin 6 → Int) : Int :=
  (List.finRange 6).foldl (fun acc i => acc + x i * y i) 0

def quadForm (x : Fin 6 → Int) : Int :=
  (List.finRange 6).foldl (fun acc u =>
    acc + x u * ((List.finRange 6).foldl (fun acc2 v => acc2 + dlEntry u v * x v) 0)) 0

def vecOfList (xs : List Int) (i : Fin 6) : Int := xs.getD i.val 0

def b0 : Fin 6 → Int := vecOfList [1, 3, 3, -1, -3, -3]
def b1 : Fin 6 → Int := vecOfList [0, 0, 0, 0, -1, 1]
def b2 : Fin 6 → Int := vecOfList [0, 1, -1, 0, 0, 0]

/-- b0, b1, b2 are pairwise orthogonal, nonzero, and their Rayleigh sum is 580/38 + 22/2 + 22/2 > 37. -/
theorem bb_rayleigh_witness_refutes_dl :
    dotVec b0 b1 = 0 ∧ dotVec b0 b2 = 0 ∧ dotVec b1 b2 = 0 ∧
    dotVec b0 b0 = 38 ∧ dotVec b1 b1 = 2 ∧ dotVec b2 b2 = 2 ∧
    quadForm b0 = 580 ∧ quadForm b1 = 22 ∧ quadForm b2 = 22 ∧
    580 * 1 + 22 * 19 + 22 * 19 > 37 * 38 := by
  decide

end GraffitiLean.Brouwer_DL_Barbell33
