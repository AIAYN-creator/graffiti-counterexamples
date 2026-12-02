/-
  Formal Lean 4 certificate refuting the Distance-Laplacian Brouwer Conjecture
  (Zhou, Wang & Chai 2025; Silin Huang arXiv:2606.06945 Oct 2026) in the diameter-3 regime:
    sum_{i=1}^r partial_i^L(G) <= W(G) + C(r+2, 3)

  Witness: 8-vertex connected graph of diameter 3 (triangle 0-2-7 + 5 leaves),
    edges [(0,2),(0,7),(0,6),(0,5),(1,7),(2,7),(2,4),(3,7)]:
    - simple, connected, diameter = 3, W(G) = 56, bound at r=4 is 56 + C(6,3) = 76
    - Four pairwise orthogonal nonzero integer vectors v0, v1, v2, v3 have exact
      Rayleigh quotient sum > 76 (76.28048 > 76).
      By Ky Fan's variational principle, sum_{i=1}^4 partial_i^L >= 76.28048 > 76.
-/

namespace GraffitiLean.Brouwer_DL_D3N8

def gEdges : List (Nat × Nat) :=
  [(0, 2), (0, 7), (0, 6), (0, 5), (1, 7), (2, 7), (2, 4), (3, 7)]

def gAdj (u v : Fin 8) : Bool :=
  gEdges.any fun (a, b) => (a == u.val && b == v.val) || (b == u.val && a == v.val)

theorem g_simple :
    (∀ u : Fin 8, gAdj u u = false) ∧
    (∀ u v : Fin 8, gAdj u v = gAdj v u) := by
  decide

def stepDist (d : Fin 8 → Fin 8 → Nat) (u v : Fin 8) : Nat :=
  (List.finRange 8).foldl (fun acc w => min acc (d u w + d w v)) (d u v)

def initDist (u v : Fin 8) : Nat :=
  if u == v then 0 else if gAdj u v then 1 else 100

def gDist : Fin 8 → Fin 8 → Nat :=
  let d1 := stepDist initDist
  let d2 := stepDist d1
  stepDist d2

/-- Connected and diameter <= 3: every pair has distance <= 3. -/
theorem g_diameter_le_3 : ∀ u v : Fin 8, gDist u v ≤ 3 := by
  decide

def gTrans (u : Fin 8) : Nat :=
  (List.finRange 8).foldl (fun acc v => acc + gDist u v) 0

def gTwoW : Nat :=
  (List.finRange 8).foldl (fun acc u => acc + gTrans u) 0

/-- 2 * W(G) = 112, so W(G) = 56. -/
theorem g_wiener_56 : gTwoW = 112 := by
  decide

def dlEntry (u v : Fin 8) : Int :=
  if u == v then (gTrans u : Int) else -(gDist u v : Int)

def dotVec (x y : Fin 8 → Int) : Int :=
  (List.finRange 8).foldl (fun acc i => acc + x i * y i) 0

def quadForm (x : Fin 8 → Int) : Int :=
  (List.finRange 8).foldl (fun acc u =>
    acc + x u * ((List.finRange 8).foldl (fun acc2 v => acc2 + dlEntry u v * x v) 0)) 0

def vecOfList (xs : List Int) (i : Fin 8) : Int := xs.getD i.val 0

def v0 : Fin 8 → Int := vecOfList [-1, 6, 0, 6, 0, -6, -6, 1]
def v1 : Fin 8 → Int := vecOfList [1, 3, -1, 3, -11, 3, 3, 1]
def v2 : Fin 8 → Int := vecOfList [0, -5, 0, 5, 0, -7, 7, 0]
def v3 : Fin 8 → Int := vecOfList [0, -7, 0, 7, 0, 5, -5, 0]

/-- v0..v3 are pairwise orthogonal, nonzero, and their Rayleigh sum exceeds W + C(6,3) = 76. -/
theorem g_rayleigh_witness_refutes_dl :
    dotVec v0 v1 = 0 ∧ dotVec v0 v2 = 0 ∧ dotVec v0 v3 = 0 ∧
    dotVec v1 v2 = 0 ∧ dotVec v1 v3 = 0 ∧ dotVec v2 v3 = 0 ∧
    dotVec v0 v0 = 146 ∧ dotVec v1 v1 = 160 ∧ dotVec v2 v2 = 148 ∧ dotVec v3 v3 = 148 ∧
    quadForm v0 * 160 * 148 + quadForm v1 * 146 * 148 +
      (quadForm v2 + quadForm v3) * 146 * 160 > 76 * 146 * 160 * 148 := by
  decide

end GraffitiLean.Brouwer_DL_D3N8
