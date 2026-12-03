/-
  Formal Lean 4 certificate refuting BOTH the Distance-Laplacian and Distance Signless Laplacian
  Brouwer Conjectures in the (D = 5, delta >= 2) regime:
    sum_{i=1}^r lambda_i(D^L / D^Q) <= W(G) + C(r+2, 3)

  Witness: K_3 - u - v - K_3 on Fin 8 (n = 8, m = 9),
    edges [(0,1),(0,2),(1,2),(2,3),(3,4),(4,5),(5,6),(5,7),(6,7)]:
    - simple, connected, min_deg >= 2, diameter = 5, W(G) = 72, bound at r=5 is 72 + C(7,3) = 107.
    - D^L: 5 pairwise orthogonal nonzero integer vectors v0..v4 have exact Rayleigh sum
      33575/297 = 113.0471... > 107.
    - D^Q: 5 pairwise orthogonal nonzero integer vectors q0..q4 have exact Rayleigh sum
      9381/85 = 110.3647... > 107.
    - End-to-end eigenvalue bounds via Ky Fan are proved in `lean_spectral/`.
-/

namespace GraffitiLean.Brouwer_DL_D5N8

def gEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (5, 7), (6, 7)]

def gAdj (u v : Fin 8) : Bool :=
  gEdges.any fun (a, b) => (a == u.val && b == v.val) || (b == u.val && a == v.val)

def gDeg (u : Fin 8) : Nat :=
  (List.finRange 8).countP (fun v => gAdj u v)

theorem g_simple_and_min_deg :
    (∀ u : Fin 8, gAdj u u = false) ∧
    (∀ u v : Fin 8, gAdj u v = gAdj v u) ∧
    (∀ u : Fin 8, gDeg u ≥ 2) := by
  decide

def stepDist (d : Fin 8 → Fin 8 → Nat) (u v : Fin 8) : Nat :=
  (List.finRange 8).foldl (fun acc w => min acc (d u w + d w v)) (d u v)

def initDist (u v : Fin 8) : Nat :=
  if u == v then 0 else if gAdj u v then 1 else 100

def gDist : Fin 8 → Fin 8 → Nat :=
  let d1 := stepDist initDist
  let d2 := stepDist d1
  let d3 := stepDist d2
  let d4 := stepDist d3
  stepDist d4

/-- Connected with diameter = 5: every pair has distance <= 5 and dist(0, 7) = 5. -/
theorem g_diameter_5 :
    (∀ u v : Fin 8, gDist u v ≤ 5) ∧ gDist 0 7 = 5 := by
  decide

def gTrans (u : Fin 8) : Nat :=
  (List.finRange 8).foldl (fun acc v => acc + gDist u v) 0

def gTwoW : Nat :=
  (List.finRange 8).foldl (fun acc u => acc + gTrans u) 0

/-- 2 * W(G) = 144, so W(G) = 72. -/
theorem g_wiener_72 : gTwoW = 144 := by
  decide

def dlEntry (u v : Fin 8) : Int :=
  if u == v then (gTrans u : Int) else -(gDist u v : Int)

def dqEntry (u v : Fin 8) : Int :=
  if u == v then (gTrans u : Int) else (gDist u v : Int)

def dotVec (x y : Fin 8 → Int) : Int :=
  (List.finRange 8).foldl (fun acc i => acc + x i * y i) 0

def quadForm (x : Fin 8 → Int) : Int :=
  (List.finRange 8).foldl (fun acc u =>
    acc + x u * ((List.finRange 8).foldl (fun acc2 v => acc2 + dlEntry u v * x v) 0)) 0

def dqQuadForm (x : Fin 8 → Int) : Int :=
  (List.finRange 8).foldl (fun acc u =>
    acc + x u * ((List.finRange 8).foldl (fun acc2 v => acc2 + dqEntry u v * x v) 0)) 0

def vecOfList (xs : List Int) (i : Fin 8) : Int := xs.getD i.val 0

def v0 : Fin 8 → Int := vecOfList [7, 7, 3, 1, -1, -3, -7, -7]
def v1 : Fin 8 → Int := vecOfList [1, -1, 0, 0, 0, 0, 0, 0]
def v2 : Fin 8 → Int := vecOfList [0, 0, 0, 0, 0, 0, 1, -1]
def v3 : Fin 8 → Int := vecOfList [1, 1, -1, -1, -1, -1, 1, 1]
def v4 : Fin 8 → Int := vecOfList [-1, -1, 4, 2, -2, -4, 1, 1]

theorem g_rayleigh_witness_refutes_dl :
    dotVec v0 v1 = 0 ∧ dotVec v0 v2 = 0 ∧ dotVec v0 v3 = 0 ∧ dotVec v0 v4 = 0 ∧
    dotVec v1 v2 = 0 ∧ dotVec v1 v3 = 0 ∧ dotVec v1 v4 = 0 ∧
    dotVec v2 v3 = 0 ∧ dotVec v2 v4 = 0 ∧ dotVec v3 v4 = 0 ∧
    dotVec v0 v0 = 216 ∧ dotVec v1 v1 = 2 ∧ dotVec v2 v2 = 2 ∧ dotVec v3 v3 = 8 ∧ dotVec v4 v4 = 44 ∧
    quadForm v0 * 11 + (quadForm v1 + quadForm v2) * 1188 +
      quadForm v3 * 297 + quadForm v4 * 54 > 107 * 2376 := by
  decide

def q0 : Fin 8 → Int := vecOfList [2, 2, 1, 1, 1, 1, 2, 2]
def q1 : Fin 8 → Int := vecOfList [1, -1, 0, 0, 0, 0, 0, 0]
def q2 : Fin 8 → Int := vecOfList [0, 0, 0, 0, 0, 0, 1, -1]
def q3 : Fin 8 → Int := vecOfList [-2, -2, 3, 0, 0, -3, 2, 2]
def q4 : Fin 8 → Int := vecOfList [-1, -1, 4, 0, 0, 4, -1, -1]

theorem g_rayleigh_witness_refutes_dq :
    dotVec q0 q1 = 0 ∧ dotVec q0 q2 = 0 ∧ dotVec q0 q3 = 0 ∧ dotVec q0 q4 = 0 ∧
    dotVec q1 q2 = 0 ∧ dotVec q1 q3 = 0 ∧ dotVec q1 q4 = 0 ∧
    dotVec q2 q3 = 0 ∧ dotVec q2 q4 = 0 ∧ dotVec q3 q4 = 0 ∧
    dotVec q0 q0 = 20 ∧ dotVec q1 q1 = 2 ∧ dotVec q2 q2 = 2 ∧ dotVec q3 q3 = 34 ∧ dotVec q4 q4 = 36 ∧
    dqQuadForm q0 * 153 + (dqQuadForm q1 + dqQuadForm q2) * 1530 +
      dqQuadForm q3 * 90 + dqQuadForm q4 * 85 > 107 * 3060 := by
  decide

end GraffitiLean.Brouwer_DL_D5N8
