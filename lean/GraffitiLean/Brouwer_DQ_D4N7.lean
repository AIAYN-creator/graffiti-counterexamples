/-
  Formal Lean 4 certificate refuting the Distance Signless Laplacian Brouwer Conjecture
  (Alhevaz et al. 2021; Zhang, Wang & Miao, J. Comb. Optim. Nov 2026) in the diameter-4 regime:
    sum_{i=1}^k rho_i^Q(G) <= W(G) + C(k+2, 3)

  Witness: Symmetric 3-branch spider tree S_{2,2,2} on Fin 7 (n = 7, m = 6),
    edges [(0,1),(0,2),(0,3),(1,4),(2,5),(3,6)]:
    - simple, connected tree (non-path, deg(0) = 3), diameter = 4, W(G) = 48, bound at k=4 is 48 + C(6,3) = 68
    - Four pairwise orthogonal nonzero integer vectors v0, v1, v2, v3 have exact
      Rayleigh quotient sum 62822/901 = 69.72475... > 68.
      By Ky Fan's variational principle, sum_{i=1}^4 rho_i^Q >= 62822/901 > 68.
-/

namespace GraffitiLean.Brouwer_DQ_D4N7

def gEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6)]

def gAdj (u v : Fin 7) : Bool :=
  gEdges.any fun (a, b) => (a == u.val && b == v.val) || (b == u.val && a == v.val)

def gDeg (u : Fin 7) : Nat :=
  (List.finRange 7).countP (fun v => gAdj u v)

theorem g_simple_and_non_path :
    (∀ u : Fin 7, gAdj u u = false) ∧
    (∀ u v : Fin 7, gAdj u v = gAdj v u) ∧
    gDeg 0 = 3 := by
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

/-- Connected with diameter = 4: every pair has distance <= 4 and dist(4, 5) = 4. -/
theorem g_diameter_4 :
    (∀ u v : Fin 7, gDist u v ≤ 4) ∧ gDist 4 5 = 4 := by
  decide

def gTrans (u : Fin 7) : Nat :=
  (List.finRange 7).foldl (fun acc v => acc + gDist u v) 0

def gTwoW : Nat :=
  (List.finRange 7).foldl (fun acc u => acc + gTrans u) 0

/-- 2 * W(G) = 96, so W(G) = 48. -/
theorem g_wiener_48 : gTwoW = 96 := by
  decide

def dqEntry (u v : Fin 7) : Int :=
  if u == v then (gTrans u : Int) else (gDist u v : Int)

def dotVec (x y : Fin 7 → Int) : Int :=
  (List.finRange 7).foldl (fun acc i => acc + x i * y i) 0

def quadForm (x : Fin 7 → Int) : Int :=
  (List.finRange 7).foldl (fun acc u =>
    acc + x u * ((List.finRange 7).foldl (fun acc2 v => acc2 + dqEntry u v * x v) 0)) 0

def vecOfList (xs : List Int) (i : Fin 7) : Int := xs.getD i.val 0

def v0 : Fin 7 → Int := vecOfList [2, 3, 3, 3, 5, 5, 5]
def v1 : Fin 7 → Int := vecOfList [0, 1, -1, 0, -2, 2, 0]
def v2 : Fin 7 → Int := vecOfList [0, 1, 1, -2, -2, -2, 4]
def v3 : Fin 7 → Int := vecOfList [0, -5, -5, -5, 3, 3, 3]

/-- v0..v3 are pairwise orthogonal, nonzero, and their Rayleigh sum 62822/901 exceeds W + C(6,3) = 68. -/
theorem g_rayleigh_witness_refutes_dq :
    dotVec v0 v1 = 0 ∧ dotVec v0 v2 = 0 ∧ dotVec v0 v3 = 0 ∧
    dotVec v1 v2 = 0 ∧ dotVec v1 v3 = 0 ∧ dotVec v2 v3 = 0 ∧
    dotVec v0 v0 = 106 ∧ dotVec v1 v1 = 10 ∧ dotVec v2 v2 = 30 ∧ dotVec v3 v3 = 102 ∧
    quadForm v0 * 10 * 30 * 102 + quadForm v1 * 106 * 30 * 102 +
      quadForm v2 * 106 * 10 * 102 + quadForm v3 * 106 * 10 * 30 >
      68 * 106 * 10 * 30 * 102 := by
  decide

end GraffitiLean.Brouwer_DQ_D4N7
