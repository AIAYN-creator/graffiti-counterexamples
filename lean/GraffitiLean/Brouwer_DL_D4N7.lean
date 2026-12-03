/-
  Formal Lean 4 certificate refuting the Distance-Laplacian Brouwer Conjecture
  (Zhou, Wang & Chai 2025; Silin Huang arXiv:2606.06945 Oct 2026) in the diameter-4, delta >= 2 regime:
    sum_{i=1}^r partial_i^L(G) <= W(G) + C(r+2, 3)

  Witness: K_3 - v - K_3 on Fin 7 (n = 7, m = 8),
    edges [(0,1),(0,2),(1,2),(2,3),(3,4),(4,5),(4,6),(5,6)]:
    - simple, connected, min_deg >= 2, diameter = 4, W(G) = 46, bound at r=4 is 46 + C(6,3) = 66
    - Four pairwise orthogonal nonzero integer vectors v0, v1, v2, v3 have exact
      Rayleigh quotient sum 1858/27 = 68.8148... > 66.
      By Ky Fan's variational principle, sum_{i=1}^4 partial_i^L >= 1858/27 > 66.
-/

namespace GraffitiLean.Brouwer_DL_D4N7

def gEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6)]

def gAdj (u v : Fin 7) : Bool :=
  gEdges.any fun (a, b) => (a == u.val && b == v.val) || (b == u.val && a == v.val)

def gDeg (u : Fin 7) : Nat :=
  (List.finRange 7).countP (fun v => gAdj u v)

theorem g_simple_and_min_deg :
    (∀ u : Fin 7, gAdj u u = false) ∧
    (∀ u v : Fin 7, gAdj u v = gAdj v u) ∧
    (∀ u : Fin 7, gDeg u ≥ 2) := by
  decide

def stepDist (d : Fin 7 → Fin 7 → Nat) (u v : Fin 7) : Nat :=
  (List.finRange 7).foldl (fun acc w => min acc (d u w + d w v)) (d u v)

def initDist (u v : Fin 7) : Nat :=
  if u == v then 0 else if gAdj u v then 1 else 100

def gDist : Fin 7 → Fin 7 → Nat :=
  let d1 := stepDist initDist
  let d2 := stepDist d1
  let d3 := stepDist d2
  stepDist d3

/-- Connected with diameter = 4: every pair has distance <= 4 and dist(0, 6) = 4. -/
theorem g_diameter_4 :
    (∀ u v : Fin 7, gDist u v ≤ 4) ∧ gDist 0 6 = 4 := by
  decide

def gTrans (u : Fin 7) : Nat :=
  (List.finRange 7).foldl (fun acc v => acc + gDist u v) 0

def gTwoW : Nat :=
  (List.finRange 7).foldl (fun acc u => acc + gTrans u) 0

/-- 2 * W(G) = 92, so W(G) = 46. -/
theorem g_wiener_46 : gTwoW = 92 := by
  decide

def dlEntry (u v : Fin 7) : Int :=
  if u == v then (gTrans u : Int) else -(gDist u v : Int)

def dotVec (x y : Fin 7 → Int) : Int :=
  (List.finRange 7).foldl (fun acc i => acc + x i * y i) 0

def quadForm (x : Fin 7 → Int) : Int :=
  (List.finRange 7).foldl (fun acc u =>
    acc + x u * ((List.finRange 7).foldl (fun acc2 v => acc2 + dlEntry u v * x v) 0)) 0

def vecOfList (xs : List Int) (i : Fin 7) : Int := xs.getD i.val 0

def v0 : Fin 7 → Int := vecOfList [5, 5, 2, 0, -2, -5, -5]
def v1 : Fin 7 → Int := vecOfList [1, -1, 0, 0, 0, 0, 0]
def v2 : Fin 7 → Int := vecOfList [0, 0, 0, 0, 0, 1, -1]
def v3 : Fin 7 → Int := vecOfList [-3, -3, 4, 4, 4, -3, -3]

/-- v0..v3 are pairwise orthogonal, nonzero, and their Rayleigh sum 1858/27 exceeds W + C(6,3) = 66. -/
theorem g_rayleigh_witness_refutes_dl :
    dotVec v0 v1 = 0 ∧ dotVec v0 v2 = 0 ∧ dotVec v0 v3 = 0 ∧
    dotVec v1 v2 = 0 ∧ dotVec v1 v3 = 0 ∧ dotVec v2 v3 = 0 ∧
    dotVec v0 v0 = 108 ∧ dotVec v1 v1 = 2 ∧ dotVec v2 v2 = 2 ∧ dotVec v3 v3 = 84 ∧
    quadForm v0 * 2 * 84 + (quadForm v1 + quadForm v2) * 108 * 84 +
      quadForm v3 * 108 * 2 > 66 * 108 * 2 * 84 := by
  decide

def dqEntry (u v : Fin 7) : Int :=
  if u == v then (gTrans u : Int) else (gDist u v : Int)

def dqQuadForm (x : Fin 7 → Int) : Int :=
  (List.finRange 7).foldl (fun acc u =>
    acc + x u * ((List.finRange 7).foldl (fun acc2 v => acc2 + dqEntry u v * x v) 0)) 0

def q0 : Fin 7 → Int := vecOfList [2, 2, 1, 1, 1, 2, 2]
def q1 : Fin 7 → Int := vecOfList [1, -1, 0, 0, 0, 0, 0]
def q2 : Fin 7 → Int := vecOfList [0, 0, 0, 0, 0, 1, -1]
def q3 : Fin 7 → Int := vecOfList [1, 1, -1, 0, 1, -1, -1]

/-- K_3 - v - K_3 also refutes Brouwer D^Q in (D=4, delta>=2) at k=4:
    Rayleigh sum = 14 + 14 + 11 + 520/19 = 1261/19 > 66 = W + C(6,3). -/
theorem g_rayleigh_witness_refutes_dq :
    dotVec q0 q1 = 0 ∧ dotVec q0 q2 = 0 ∧ dotVec q0 q3 = 0 ∧
    dotVec q1 q2 = 0 ∧ dotVec q1 q3 = 0 ∧ dotVec q2 q3 = 0 ∧
    dotVec q0 q0 = 19 ∧ dotVec q1 q1 = 2 ∧ dotVec q2 q2 = 2 ∧ dotVec q3 q3 = 6 ∧
    dqQuadForm q0 * 2 * 6 + (dqQuadForm q1 + dqQuadForm q2) * 19 * 6 +
      dqQuadForm q3 * 19 * 2 > 66 * 19 * 2 * 6 := by
  decide

end GraffitiLean.Brouwer_DL_D4N7
