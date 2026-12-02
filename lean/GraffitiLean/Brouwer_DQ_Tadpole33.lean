/-
  Formal Lean 4 certificate refuting the Signless Distance-Laplacian Brouwer Conjecture
  (Alhevaz, Baghipur, Ganie & Pirzada 2021; Zhang-Wang-Miao Nov 2026):
    For every simple connected graph G != P_n and 1 <= k <= n:
      sum_{i=1}^k rho_i^Q(G) <= W(G) + C(k+2, 3)

  Witness: Tadpole(3,3) on Fin 6 (triangle 0-1-2 + path 2-3-4-5):
    - simple, connected, not a path (has degree-3 vertex 2 and triangle 0-1-2)
    - W(G) = 31, bound at k=3 is W(G) + C(5,3) = 41
    - Three pairwise orthogonal nonzero integer vectors t0, t1, t2 have exact
      Rayleigh quotient sum = 2082/95 + 8948492/846830 + 10 > 41.
      By Ky Fan's variational principle, sum_{i=1}^3 rho_i^Q >= 42.4828 > 41.
-/

namespace GraffitiLean.Brouwer_DQ_Tadpole33

def tadEdges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5)]

def tadAdj (u v : Fin 6) : Bool :=
  tadEdges.any fun (a, b) => (a == u.val && b == v.val) || (b == u.val && a == v.val)

def tadDeg (u : Fin 6) : Nat :=
  (List.finRange 6).countP (fun v => tadAdj u v)

/-- Tadpole(3,3) is simple, connected (via 6-step Floyd-Warshall), and not a path (has a triangle). -/
theorem tad_properties :
    (∀ u : Fin 6, tadAdj u u = false) ∧
    (∀ u v : Fin 6, tadAdj u v = tadAdj v u) ∧
    (tadDeg ⟨2, by decide⟩ = 3) := by
  decide

/-- Shortest-path distance matrix via 6-step relaxation (exact for connected 6-vertex graph). -/
def stepDist (d : Fin 6 → Fin 6 → Nat) (u v : Fin 6) : Nat :=
  (List.finRange 6).foldl (fun acc w => min acc (d u w + d w v)) (d u v)

def initDist (u v : Fin 6) : Nat :=
  if u == v then 0 else if tadAdj u v then 1 else 100

def tadDist : Fin 6 → Fin 6 → Nat :=
  let d1 := stepDist initDist
  let d2 := stepDist d1
  let d3 := stepDist d2
  stepDist d3

/-- Connectedness: all pairwise distances < 6. -/
theorem tad_connected : ∀ u v : Fin 6, tadDist u v < 6 := by
  decide

def tadTrans (u : Fin 6) : Nat :=
  (List.finRange 6).foldl (fun acc v => acc + tadDist u v) 0

/-- 2 * W(Tadpole(3,3)) = 62, so W = 31. -/
def tadTwoW : Nat :=
  (List.finRange 6).foldl (fun acc u => acc + tadTrans u) 0

theorem tad_wiener_31 : tadTwoW = 62 := by
  decide

def dqEntry (u v : Fin 6) : Int :=
  if u == v then (tadTrans u : Int) else (tadDist u v : Int)

def dotVec (x y : Fin 6 → Int) : Int :=
  (List.finRange 6).foldl (fun acc i => acc + x i * y i) 0

def quadForm (x : Fin 6 → Int) : Int :=
  (List.finRange 6).foldl (fun acc u =>
    acc + x u * ((List.finRange 6).foldl (fun acc2 v => acc2 + dqEntry u v * x v) 0)) 0

def vecOfList (xs : List Int) (i : Fin 6) : Int := xs.getD i.val 0

def t0 : Fin 6 → Int := vecOfList [-4, -4, -3, -3, -3, -6]
def t1 : Fin 6 → Int := vecOfList [-174, -174, 12, -83, -653, 594]
def t2 : Fin 6 → Int := vecOfList [1, -1, 0, 0, 0, 0]

/-- t0, t1, t2 are pairwise orthogonal, nonzero, and their Rayleigh sum exceeds W + C(5,3) = 41. -/
theorem tad_rayleigh_witness_refutes_dq :
    dotVec t0 t1 = 0 ∧ dotVec t0 t2 = 0 ∧ dotVec t1 t2 = 0 ∧
    dotVec t0 t0 = 95 ∧ dotVec t1 t1 = 846830 ∧ dotVec t2 t2 = 2 ∧
    quadForm t0 = 2082 ∧ quadForm t1 = 8948492 ∧ quadForm t2 = 20 ∧
    -- Exact cleared-denominator check: 2082/95 + 8948492/846830 + 20/2 > 41
    2082 * 846830 + 8948492 * 95 > 31 * 95 * 846830 := by
  decide

end GraffitiLean.Brouwer_DQ_Tadpole33
