import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Combinatorial distance bounds behind the Brouwer `D^L` / `D^Q` closures

Every statement uses Mathlib's `SimpleGraph.dist`. Most of them need only connectivity; the two-vertex
transmission jump needs 2-connectivity, which is defined here as `IsTwoConnected`.

1. **Quadratic distance bound.**
   * `sq_le_of_lt_diam` : `1 ≤ d ≤ D - 1  ⇒  d² ≤ D·d - (D - 1)`.
   * `sq_le_with_excess` : `1 ≤ d ≤ D  ⇒  d² ≤ D·d - (D - 1) + (D - 1)·[d = D]`; `sq_le_D5` is the case `D = 5`.
   * `sum_dist_sq_le` : summed over ordered pairs `u ≠ v` of a connected graph whose distances are all `≤ D`,
     `∑ d² ≤ D ∑ d - (D - 1)·#pairs + (D - 1)·#{pairs at distance D}`.
     `sum_dist_sq_le_diam` is the same with `D = diam G`.
2. **Disjoint balls and Turán for the distance-`D` graph `G^[D]`.**
   * `ball_disjoint` : if `2r < d(u, v)` then `B_r(u) ∩ B_r(v) = ∅`. With `r = ⌊(D-1)/2⌋` this covers every pair
     at distance `D` (`ball_disjoint_of_dist_eq`).
   * `card_mul_le_of_ball` : if `S` is a clique of `G^[D]` and every ball `B_r(u)` with `u ∈ S` has at least
     `m` vertices, then `|S|·m ≤ n`.
   * `distGraph_cliqueFree` / `distGraph_card_edgeFinset_le` : under that ball hypothesis, `G^[D]` is
     `K_{⌊n/m⌋+1}`-free and `|E(G^[D])| ≤ turanNumber n ⌊n/m⌋` (Mathlib's Turán theorem).
     The lower bound `m` on ball sizes is a **hypothesis**; see the boundary note below.
3. **Transmissions** `Tr(v) = ∑_w d(v, w)`.
   * `trans_add_degree_ge` : `Tr(v) + deg(v) ≥ 2(n - 1)`, so `Tr(v) ≥ 2n - 2 - Δ`.
   * `trans_adj` : adjacent `u, v` satisfy `Tr(u) + 2 ≤ Tr(v) + n`, i.e. `Tr(u) - Tr(v) ≤ n - 2`.
   * `trans_lipschitz` : `Tr(u) + 2·d(u,v) ≤ Tr(v) + n·d(u,v)`, i.e. `Tr(u) ≤ Tr(v) + (n-2)·d(u,v)`.
   * `trans_gap` / `sorted_trans_succ_le` : sorted transmissions have no gap larger than `n - 2`, so
     `x_{j+1} - x_j ≤ n - 2` (connected graphs).
   * `sorted_trans_add_two_le` : in a 2-connected graph, `x_{j+2} - x_j ≤ n - 2`.

## Boundary: what is assumed rather than proved
* The ball-size lower bound needs 2-connectivity: a vertex lies on a long cycle, hence `|B_r(u)| ≥ 2r + 1`,
  which is Menger-type reasoning not available in Mathlib. It is therefore a hypothesis `hball`.
* With `r = ⌊(D-1)/2⌋`, the bound `|B_r(u)| ≥ D` holds for `D = 5` (`2r + 1 = 5`) but **fails for `D = 4`**:
  the cycle `C₈` is 2-connected with diameter 4, yet `|B₁(u)| = 3`. For `D = 4` the packing argument gives
  `|S| ≤ ⌊n/3⌋`, not `⌊n/4⌋`.
* Turán is applied to `G^[D]` on the whole vertex set (`turanNumber n ⌊n/m⌋`); restricting to the vertices
  `V_D` that have a partner at distance `D` is not formalized here.
-/

open Finset SimpleGraph

namespace LeanSpectral.BrouwerGraphBounds

/-! ## 1. Quadratic distance bound -/

theorem sq_le_of_lt_diam {D d : ℤ} (h1 : 1 ≤ d) (h2 : d ≤ D - 1) : d ^ 2 ≤ D * d - (D - 1) := by
  nlinarith

theorem sq_le_with_excess {D d : ℤ} (h1 : 1 ≤ d) (h2 : d ≤ D) :
    d ^ 2 ≤ D * d - (D - 1) + (D - 1) * (if d = D then 1 else 0) := by
  split_ifs with h
  · subst h; nlinarith
  · have : d ≤ D - 1 := by omega
    have := sq_le_of_lt_diam h1 this
    linarith

theorem sq_le_D5 {d : ℤ} (h1 : 1 ≤ d) (h2 : d ≤ 5) : d ^ 2 ≤ 5 * d - 4 + 4 * (if d = 5 then 1 else 0) := by
  have := sq_le_with_excess (D := 5) h1 h2
  norm_num at this ⊢
  linarith

section graph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [DecidableEq V] in
/-- Summed form over ordered pairs `u ≠ v`. -/
theorem sum_dist_sq_le (hconn : G.Connected) {D : ℕ} (hD : ∀ u v, G.dist u v ≤ D) :
    ∑ p ∈ (univ : Finset V).offDiag, ((G.dist p.1 p.2 : ℤ)) ^ 2 ≤
      D * ∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℤ) - (D - 1) * (univ : Finset V).offDiag.card +
        (D - 1) * ((univ : Finset V).offDiag.filter fun p => G.dist p.1 p.2 = D).card := by
  have key : ∀ p ∈ (univ : Finset V).offDiag, ((G.dist p.1 p.2 : ℤ)) ^ 2 ≤
      D * (G.dist p.1 p.2 : ℤ) - (D - 1) + (D - 1) * (if G.dist p.1 p.2 = D then 1 else 0) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (mem_offDiag.1 hp).2.2
    have h1 : (1 : ℤ) ≤ G.dist p.1 p.2 := by exact_mod_cast hconn.pos_dist_of_ne hne
    have h2 := hD p.1 p.2
    by_cases h : G.dist p.1 p.2 = D
    · simp only [h, ↓reduceIte]; nlinarith
    · simp only [h, ↓reduceIte]
      have h3 : (G.dist p.1 p.2 : ℤ) ≤ D - 1 := by omega
      have := sq_le_of_lt_diam h1 h3
      linarith
  calc ∑ p ∈ (univ : Finset V).offDiag, ((G.dist p.1 p.2 : ℤ)) ^ 2
      ≤ ∑ p ∈ (univ : Finset V).offDiag,
          (D * (G.dist p.1 p.2 : ℤ) - (D - 1) + (D - 1) * (if G.dist p.1 p.2 = D then 1 else 0)) :=
        sum_le_sum key
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_filter, nsmul_eq_mul]
      push_cast
      ring

omit [DecidableEq V] in
/-- `sum_dist_sq_le` with `D = diam G`. -/
theorem sum_dist_sq_le_diam [Nonempty V] (hconn : G.Connected) :
    ∑ p ∈ (univ : Finset V).offDiag, ((G.dist p.1 p.2 : ℤ)) ^ 2 ≤
      G.diam * ∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℤ) -
        (G.diam - 1) * (univ : Finset V).offDiag.card +
        (G.diam - 1) * ((univ : Finset V).offDiag.filter fun p => G.dist p.1 p.2 = G.diam).card :=
  sum_dist_sq_le G hconn fun _ _ => dist_le_diam ((connected_iff_ediam_ne_top (G := G)).1 hconn)

/-! ## 2. Disjoint balls, cliques of `G^[D]`, Turán -/

/-- Closed ball of radius `r`. -/
noncomputable def ball (u : V) (r : ℕ) : Finset V := univ.filter fun w => G.dist u w ≤ r

omit [DecidableEq V] in
theorem ball_disjoint (hconn : G.Connected) {u v : V} {r : ℕ} (h : 2 * r < G.dist u v) :
    Disjoint (ball G u r) (ball G v r) := by
  rw [Finset.disjoint_left]
  intro w hu hv
  simp only [ball, mem_filter, mem_univ, true_and] at hu hv
  have := hconn.dist_triangle (u := u) (v := w) (w := v)
  rw [dist_comm (u := w)] at this
  omega

omit [DecidableEq V] in
theorem ball_disjoint_of_dist_eq (hconn : G.Connected) {u v : V} {D : ℕ} (hD : 1 ≤ D)
    (h : G.dist u v = D) : Disjoint (ball G u ((D - 1) / 2)) (ball G v ((D - 1) / 2)) :=
  ball_disjoint G hconn (by omega)

/-- Packing: pairwise far-apart centres with big balls. -/
theorem card_mul_le_of_ball (hconn : G.Connected) {S : Finset V} {r m : ℕ}
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * r < G.dist u v) (hm : ∀ u ∈ S, m ≤ (ball G u r).card) :
    S.card * m ≤ Fintype.card V := by
  have hdisj : (S : Set V).PairwiseDisjoint fun u => ball G u r :=
    fun u hu v hv huv => ball_disjoint G hconn (hS u hu v hv huv)
  calc S.card * m = ∑ _u ∈ S, m := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ S, (ball G u r).card := sum_le_sum hm
    _ = (S.biUnion fun u => ball G u r).card := (card_biUnion hdisj).symm
    _ ≤ Fintype.card V := card_le_univ _

/-- The distance-`D` graph `G^[D]`. -/
def distGraph (D : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.dist u v = D
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem distGraph_cliqueFree (hconn : G.Connected) {D m : ℕ} (hD : 1 ≤ D) (hm0 : 0 < m)
    (hball : ∀ u, m ≤ (ball G u ((D - 1) / 2)).card) :
    (distGraph G D).CliqueFree (Fintype.card V / m + 1) := by
  intro S hS
  have hcard := hS.card_eq
  have := card_mul_le_of_ball G hconn (S := S) (r := (D - 1) / 2) (m := m)
    (fun u hu v hv huv => by
      have := (hS.isClique (mem_coe.2 hu) (mem_coe.2 hv) huv).2
      omega) (fun u _ => hball u)
  rw [hcard] at this
  have hlt := (Nat.div_lt_iff_lt_mul hm0).1 (Nat.lt_succ_self (Fintype.card V / m))
  rw [Nat.succ_eq_add_one] at hlt
  omega

open Classical in
/-- **Turán bound for `G^[D]`** under the ball-size hypothesis. -/
theorem distGraph_card_edgeFinset_le (hconn : G.Connected) {D m : ℕ} (hD : 1 ≤ D) (hm0 : 0 < m)
    (hball : ∀ u, m ≤ (ball G u ((D - 1) / 2)).card) :
    (distGraph G D).edgeFinset.card ≤ turanNumber (Fintype.card V) (Fintype.card V / m) :=
  (distGraph_cliqueFree G hconn hD hm0 hball).card_edgeFinset_le

/-! ## 3. Transmissions -/

/-- Transmission `Tr(v) = ∑_w d(v, w)`. -/
noncomputable def trans (v : V) : ℕ := ∑ w, G.dist v w

theorem trans_add_degree_ge [DecidableRel G.Adj] (hconn : G.Connected) (v : V) :
    2 * (Fintype.card V - 1) ≤ trans G v + G.degree v := by
  have hdeg : G.degree v = ∑ w, if G.Adj v w then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  have hn : Fintype.card V - 1 = ∑ w, if w = v then 0 else 1 := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, filter_ne' univ v,
      card_erase_of_mem (mem_univ v), card_univ]
  rw [hn, hdeg, trans, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : w = v
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    by_cases ha : G.Adj v w
    · simp [ha, (dist_eq_one_iff_adj).2 ha]
    · simp only [ha, ↓reduceIte]
      have h1 := hconn.pos_dist_of_ne (Ne.symm hw)
      have h2 : G.dist v w ≠ 1 := fun h => ha ((dist_eq_one_iff_adj).1 h)
      omega

/-- `Tr(v) ≥ 2n - 2 - Δ`. -/
theorem trans_ge [DecidableRel G.Adj] (hconn : G.Connected) (v : V) :
    2 * (Fintype.card V - 1) ≤ trans G v + G.maxDegree :=
  (trans_add_degree_ge G hconn v).trans (by have := G.degree_le_maxDegree v; omega)

/-- **Adjacent transmissions differ by at most `n - 2`:** `Tr(u) + 2 ≤ Tr(v) + n`. -/
theorem trans_adj (hconn : G.Connected) {u v : V} (h : G.Adj u v) :
    trans G u + 2 ≤ trans G v + Fintype.card V := by
  have hpt : ∀ w, G.dist u w ≤ G.dist v w + 1 := fun w => by
    have := hconn.dist_triangle (u := u) (v := v) (w := w)
    rw [(dist_eq_one_iff_adj).2 h] at this; omega
  have hsum : trans G v + Fintype.card V = ∑ w, (G.dist v w + 1) := by
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, trans]
  rw [hsum, trans, ← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ (mem_univ u)]
  have hu : G.dist u u = 0 := dist_self
  have hvu : G.dist v u = 1 := (dist_eq_one_iff_adj).2 h.symm
  rw [hu, hvu]
  have := sum_le_sum fun w (_ : w ∈ univ.erase u) => hpt w
  omega

/-- Along a walk of length `ℓ`: `Tr(u) + 2ℓ ≤ Tr(v) + nℓ`. -/
theorem trans_walk (hconn : G.Connected) {u v : V} (p : G.Walk u v) :
    trans G u + 2 * p.length ≤ trans G v + Fintype.card V * p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := trans_adj G hconn h
    simp only [Walk.length_cons]
    nlinarith

/-- **Lipschitz property:** `Tr(u) + 2 d(u,v) ≤ Tr(v) + n d(u,v)`, i.e. `Tr(u) ≤ Tr(v) + (n-2) d(u,v)`. -/
theorem trans_lipschitz (hconn : G.Connected) (u v : V) :
    trans G u + 2 * G.dist u v ≤ trans G v + Fintype.card V * G.dist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hp]; exact trans_walk G hconn p

/-- **Upper bound from a minimiser:** `Tr(v) ≤ Tr(v*) + (n - 2)·d(v*, v)`. -/
theorem trans_le_of_center (hconn : G.Connected) (vstar v : V) :
    trans G v ≤ trans G vstar + (Fintype.card V - 2) * G.dist vstar v := by
  have := trans_lipschitz G hconn v vstar
  rw [dist_comm] at this
  have e : (Fintype.card V - 2) * G.dist vstar v + 2 * G.dist vstar v =
      Fintype.card V * G.dist vstar v ∨ Fintype.card V < 2 := by
    rcases Nat.lt_or_ge (Fintype.card V) 2 with h | h
    · exact Or.inr h
    · left; rw [← add_mul, Nat.sub_add_cancel h]
  rcases e with e | e
  · omega
  · -- `n ≤ 1`: all distances vanish
    have hz : G.dist vstar v = 0 := by
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      rw [Subsingleton.elim vstar v, dist_self]
    rw [hz] at this ⊢; omega

/-- A crossing edge: in a connected graph, a predicate true somewhere and false somewhere changes along an edge. -/
theorem exists_adj_cross {W : Type*} {H : SimpleGraph W} (hH : H.Connected) (P : W → Prop) {a b : W}
    (ha : P a) (hb : ¬ P b) : ∃ x y, H.Adj x y ∧ P x ∧ ¬ P y := by
  obtain ⟨p⟩ := hH a b
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | P x} ha hb
  exact ⟨d.fst, d.snd, d.adj, hd1, hd2⟩

/-- **No transmission gap larger than `n - 2`.** -/
theorem trans_gap (hconn : G.Connected) {t : ℕ} (h1 : ∃ v, trans G v ≤ t)
    (h2 : ∃ v, t + (Fintype.card V - 2) < trans G v) :
    ∃ w, t < trans G w ∧ trans G w ≤ t + (Fintype.card V - 2) := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_adj_cross hconn (fun v => trans G v ≤ t) ha (by
    show ¬ trans G b ≤ t; omega)
  have := trans_adj G hconn hxy.symm
  exact ⟨y, by simpa using hy, by simp at hy; omega⟩

/-- **Sorted transmissions, consecutive jump.** If `x = Tr ∘ σ` is a monotone enumeration
(`σ` a bijection `Fin n ≃ V`), then `x (j+1) ≤ x j + (n - 2)`. -/
theorem sorted_trans_succ_le (hconn : G.Connected) (σ : Fin (Fintype.card V) ≃ V)
    (hmono : Monotone fun i => trans G (σ i)) (j : ℕ) (hj : j + 1 < Fintype.card V) :
    trans G (σ ⟨j + 1, hj⟩) ≤ trans G (σ ⟨j, by omega⟩) + (Fintype.card V - 2) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw1, hw2⟩ := trans_gap G hconn (t := trans G (σ ⟨j, by omega⟩)) ⟨_, le_rfl⟩ ⟨_, hcon⟩
  obtain ⟨i, rfl⟩ := σ.surjective w
  have hij : j < i.val := by
    by_contra hle; push Not at hle
    have := hmono (show i ≤ ⟨j, by omega⟩ from hle)
    simp only at this; omega
  have := hmono (show (⟨j + 1, hj⟩ : Fin _) ≤ i from Nat.succ_le_of_lt hij)
  simp only at this; omega

/-! ### Two-connected graphs -/

/-- 2-connected: at least 3 vertices, connected, and connected after deleting any vertex. -/
def IsTwoConnected : Prop := 3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v, (G.induce ({v}ᶜ : Set V)).Connected

/-- In a 2-connected graph, a nonempty set `A` whose complement has at least two vertices has two distinct
outside neighbours. -/
theorem two_outside_nbrs (h2 : IsTwoConnected G) {A : Finset V} (hA : A.Nonempty) {b₁ b₂ : V}
    (hb₁ : b₁ ∉ A) (hb₂ : b₂ ∉ A) (hb : b₁ ≠ b₂) :
    ∃ y₁ y₂, y₁ ≠ y₂ ∧ y₁ ∉ A ∧ y₂ ∉ A ∧ (∃ x ∈ A, G.Adj x y₁) ∧ ∃ x ∈ A, G.Adj x y₂ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨x₁, y₁, h₁, hx₁, hy₁⟩ := exists_adj_cross h2.2.1 (· ∈ A) ha hb₁
  -- delete `y₁`: some vertex `b ∉ A`, `b ≠ y₁` remains
  obtain ⟨b, hbA, hby⟩ : ∃ b, b ∉ A ∧ b ≠ y₁ := by
    by_cases h : b₁ = y₁
    · exact ⟨b₂, hb₂, fun e => hb (h.trans e.symm)⟩
    · exact ⟨b₁, hb₁, h⟩
  have hay : a ≠ y₁ := fun e => hy₁ (e ▸ ha)
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_adj_cross (h2.2.2 y₁) (fun z : ({y₁}ᶜ : Set V) => z.val ∈ A)
    (a := ⟨a, hay⟩) (b := ⟨b, hby⟩) ha hbA
  refine ⟨y₁, y.val, fun e => y.2 (e ▸ rfl), hy₁, hy, ⟨x₁, hx₁, h₁⟩, x.val, hx, ?_⟩
  simpa using hxy

/-- **Sorted transmissions, two-step jump (2-connected):** `x (j+2) ≤ x j + (n - 2)`. -/
theorem sorted_trans_add_two_le (h2 : IsTwoConnected G) (σ : Fin (Fintype.card V) ≃ V)
    (hmono : Monotone fun i => trans G (σ i)) (j : ℕ) (hj : j + 2 < Fintype.card V) :
    trans G (σ ⟨j + 2, hj⟩) ≤ trans G (σ ⟨j, by omega⟩) + (Fintype.card V - 2) := by
  set A : Finset V := (univ.filter fun i : Fin (Fintype.card V) => i.val ≤ j).map σ.toEmbedding
  have memA : ∀ i : Fin (Fintype.card V), σ i ∈ A ↔ i.val ≤ j := by
    intro i; simp [A]
  obtain ⟨y₁, y₂, hne, hy₁, hy₂, ⟨x₁, hx₁, h₁⟩, x₂, hx₂, h₂⟩ := two_outside_nbrs G h2 (A := A)
    ⟨σ ⟨0, by omega⟩, (memA _).2 (Nat.zero_le _)⟩ (b₁ := σ ⟨j + 1, by omega⟩) (b₂ := σ ⟨j + 2, hj⟩)
    (fun h => by have := (memA _).1 h; simp at this) (fun h => by have := (memA _).1 h; simp at this)
    (fun h => by have := σ.injective h; simp [Fin.ext_iff] at this)
  -- every `x ∈ A` has `Tr x ≤ x j`
  have hA : ∀ x ∈ A, trans G x ≤ trans G (σ ⟨j, by omega⟩) := by
    intro x hx
    obtain ⟨i, rfl⟩ := σ.surjective x
    exact hmono (show i ≤ ⟨j, by omega⟩ from ((memA i).1 hx))
  have b₁ := trans_adj G h2.2.1 h₁.symm
  have b₂ := trans_adj G h2.2.1 h₂.symm
  have a₁ := hA x₁ hx₁
  have a₂ := hA x₂ hx₂
  obtain ⟨i₁, rfl⟩ := σ.surjective y₁
  obtain ⟨i₂, rfl⟩ := σ.surjective y₂
  have hi₁ : j < i₁.val := by have := mt (memA i₁).2 hy₁; omega
  have hi₂ : j < i₂.val := by have := mt (memA i₂).2 hy₂; omega
  have hi : i₁ ≠ i₂ := fun e => hne (e ▸ rfl)
  -- one of the two indices is at least `j + 2`
  rcases Nat.lt_or_ge (j + 1) i₁.val with hlt | hle
  · have := hmono (show (⟨j + 2, hj⟩ : Fin _) ≤ i₁ from hlt)
    simp only at this; omega
  · have hi₂' : j + 2 ≤ i₂.val := by
      have : i₁.val = j + 1 := by omega
      have : i₂.val ≠ j + 1 := fun e => hi (Fin.ext (by omega))
      omega
    have := hmono (show (⟨j + 2, hj⟩ : Fin _) ≤ i₂ from hi₂')
    simp only at this; omega

end graph

end LeanSpectral.BrouwerGraphBounds
