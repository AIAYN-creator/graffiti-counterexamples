import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic

/-!
# Regular graphs: `burning_number ≤ slater + 1`

For a finite `r`-regular simple graph `G` on `n` vertices,
`b(G) ≤ sl(G) + 1`, where `b` is the burning number and `sl` the Slater number.

Proof (maximal 2-packing). Let `P` be a maximum 2-packing (pairwise distance `≥ 3`).
* The closed neighbourhoods `N[p]`, `p ∈ P`, are pairwise disjoint and have `r + 1` vertices,
  so `|P| (r + 1) ≤ n ≤ sl(G) (r + 1)`.
* Every vertex is within distance `2` of `P` (maximality), so balls of radii `|P|+1, …, 2`
  centred at `P` cover `V`: `b ≤ |P| + 2`.
* If `|P| (r + 1) = n`, the `N[p]` partition `V` (perfect code): radii `|P|, …, 1` suffice and
  `b ≤ |P| + 1 ≤ sl + 1`. Otherwise `|P| < sl` and `b ≤ |P| + 2 ≤ sl + 1`.

Burning is taken in its covering form (Bonato–Janssen–Roshanbin): `G` burns in `k` rounds iff
`V` is covered by balls with pairwise distinct radii in `{0, …, k-1}`.  The last section proves
that this covering number coincides with
* `seqBurningNumber`: the round-by-round burning process (each round the fire spreads to all
  neighbours, then a new *unburned* source is lit, if one is left), and
* `mipBurningNumber`: GraphCalc's MIP form (sources `c₁, …, c_T`, repeats allowed, `c_t` covering
  radius `T - t`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LeanSpectral.BurningSlater

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` can be burned in `k` rounds (covering formulation): some centres `S` with pairwise
distinct radii `ρ s < k` have balls covering `V`. -/
def Burns (k : ℕ) : Prop :=
  ∃ (S : Finset V) (ρ : V → ℕ), Set.InjOn ρ S ∧ (∀ s ∈ S, ρ s < k) ∧
    ∀ v, ∃ s ∈ S, G.edist s v ≤ ρ s

/-- Burning number. -/
noncomputable def burningNumber : ℕ := sInf {k | Burns G k}

/-- Slater number: least `k` such that some `k` vertices satisfy `k + (sum of degrees) ≥ n`
(equivalently `k + d₁ + ⋯ + d_k ≥ n` with the degrees sorted decreasingly). -/
noncomputable def slater : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ Fintype.card V ≤ k + ∑ v ∈ S, G.degree v}

/-- 2-packing: distinct members are at distance `≥ 3`. -/
def IsPacking (P : Finset V) : Prop := ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 2 < G.edist a b

/-- Closed neighbourhood. -/
def cnbr (v : V) : Finset V := insert v (G.neighborFinset v)

variable {G}

theorem burns_mono {k k' : ℕ} (h : k ≤ k') : Burns G k → Burns G k' := by
  rintro ⟨S, ρ, hinj, hlt, hcov⟩
  exact ⟨S, ρ, hinj, fun s hs => (hlt s hs).trans_le h, hcov⟩

theorem edist_le_one_of_mem_cnbr {p w : V} (h : w ∈ cnbr G p) : G.edist p w ≤ 1 := by
  rcases Finset.mem_insert.1 h with rfl | h
  · simp
  · exact SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl ((G.mem_neighborFinset _ _).1 h))

theorem card_cnbr {r : ℕ} (hr : G.IsRegularOfDegree r) (v : V) : (cnbr G v).card = r + 1 := by
  rw [cnbr, card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree, hr.degree_eq]

theorem packing_disjoint {P : Finset V} (hP : IsPacking G P) :
    (P : Set V).PairwiseDisjoint (cnbr G) := by
  intro a ha b hb hab
  rw [Function.onFun, Finset.disjoint_left]
  intro w hwa hwb
  have h2 : G.edist a b ≤ 2 :=
    calc G.edist a b ≤ G.edist a w + G.edist w b := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (edist_le_one_of_mem_cnbr hwa)
          (by rw [SimpleGraph.edist_comm]; exact edist_le_one_of_mem_cnbr hwb)
      _ = 2 := one_add_one_eq_two
  exact absurd (hP a ha b hb hab) (not_lt.2 h2)

theorem card_biUnion_cnbr {r : ℕ} (hr : G.IsRegularOfDegree r) {P : Finset V}
    (hP : IsPacking G P) : (P.biUnion (cnbr G)).card = P.card * (r + 1) := by
  rw [card_biUnion (packing_disjoint hP), Finset.sum_congr rfl (fun p _ => card_cnbr hr p),
    sum_const, smul_eq_mul]

theorem exists_max_packing :
    ∃ P, IsPacking G P ∧ ∀ Q, IsPacking G Q → Q.card ≤ P.card := by
  classical
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset V)).filter (IsPacking G)) Finset.card
    ⟨∅, by simp [IsPacking]⟩
  exact ⟨P, (Finset.mem_filter.1 hP).2, fun Q hQ => hmax Q (by simp [hQ])⟩

theorem max_packing_near {P : Finset V} (hP : IsPacking G P)
    (hmax : ∀ Q, IsPacking G Q → Q.card ≤ P.card) (v : V) : ∃ p ∈ P, G.edist p v ≤ 2 := by
  by_contra h
  push Not at h
  have hv : v ∉ P := fun hv => by simpa using h v hv
  have hQ : IsPacking G (insert v P) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact absurd rfl hab
    · rw [SimpleGraph.edist_comm]; exact h b hb'
    · exact h a ha'
    · exact hP a ha' b hb' hab
  have := hmax _ hQ
  rw [card_insert_of_notMem hv] at this
  omega

/-- If every vertex is within distance `c` of `P`, then `G` burns in `|P| + c` rounds. -/
theorem burns_of_cover {P : Finset V} {c : ℕ} (hcov : ∀ v, ∃ p ∈ P, G.edist p v ≤ (c : ℕ∞)) :
    Burns G (P.card + c) := by
  classical
  let e := P.equivFin
  refine ⟨P, fun v => if h : v ∈ P then (e ⟨v, h⟩ : ℕ) + c else 0, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    simp only [ha, hb, dite_true] at hab
    have : e ⟨a, ha⟩ = e ⟨b, hb⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (e.injective this)
  · intro s hs
    simp only [hs, dite_true]
    have := (e ⟨s, hs⟩).isLt
    omega
  · intro v
    obtain ⟨p, hp, hd⟩ := hcov v
    refine ⟨p, hp, ?_⟩
    simp only [hp, dite_true]
    exact hd.trans (by exact_mod_cast Nat.le_add_left c _)

/-- **Core statement.** An `r`-regular graph on `n ≤ s (r + 1)` vertices burns in `s + 1` rounds. -/
theorem regular_burns {r : ℕ} (hr : G.IsRegularOfDegree r) {s : ℕ}
    (hs : Fintype.card V ≤ s * (r + 1)) : Burns G (s + 1) := by
  obtain ⟨P, hP, hmax⟩ := exists_max_packing (G := G)
  have hle : P.card * (r + 1) ≤ Fintype.card V := by
    rw [← card_biUnion_cnbr hr hP]; exact card_le_univ _
  by_cases heq : P.card * (r + 1) = Fintype.card V
  · -- perfect code: the closed neighbourhoods of `P` partition `V`
    have hU : P.biUnion (cnbr G) = univ :=
      eq_univ_of_card _ (by rw [card_biUnion_cnbr hr hP, heq])
    have hcov : ∀ v, ∃ p ∈ P, G.edist p v ≤ 1 := by
      intro v
      have hv : v ∈ P.biUnion (cnbr G) := hU ▸ mem_univ v
      obtain ⟨p, hp, hpv⟩ := mem_biUnion.1 hv
      exact ⟨p, hp, edist_le_one_of_mem_cnbr hpv⟩
    have hPs : P.card ≤ s := Nat.le_of_mul_le_mul_right (heq ▸ hs) (Nat.succ_pos r)
    exact burns_mono (by omega) (burns_of_cover (P := P) (c := 1) (fun v => by
      obtain ⟨p, hp, h⟩ := hcov v; exact ⟨p, hp, by exact_mod_cast h⟩))
  · have hPs : P.card < s :=
      Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le (lt_of_le_of_ne hle heq) hs)
    exact burns_mono (by omega) (burns_of_cover (P := P) (c := 2) (fun v => by
      obtain ⟨p, hp, h⟩ := max_packing_near hP hmax v; exact ⟨p, hp, by exact_mod_cast h⟩))

/-- For `r`-regular graphs, `n ≤ sl(G) (r + 1)`, i.e. `sl(G) ≥ ⌈n / (r + 1)⌉`. -/
theorem card_le_slater_mul {r : ℕ} (hr : G.IsRegularOfDegree r) :
    Fintype.card V ≤ slater G * (r + 1) := by
  have hne : {k | ∃ S : Finset V, S.card = k ∧
      Fintype.card V ≤ k + ∑ v ∈ S, G.degree v}.Nonempty :=
    ⟨Fintype.card V, univ, card_univ, Nat.le_add_right _ _⟩
  obtain ⟨S, hS, h⟩ := Nat.sInf_mem hne
  have hsum : ∑ v ∈ S, G.degree v = S.card * r := by simp [hr.degree_eq]
  rw [hsum, hS] at h
  unfold slater
  rw [mul_add_one]
  linarith

/-- **Theorem.** For every finite regular graph, `burning_number ≤ slater + 1`. -/
theorem burningNumber_le_slater_add_one {r : ℕ} (hr : G.IsRegularOfDegree r) :
    burningNumber G ≤ slater G + 1 :=
  Nat.sInf_le (regular_burns hr (card_le_slater_mul hr))

/-! ## Equivalence with the sequential burning process -/

section sequential

variable (G)

/-- `Within G a v t`: some walk from `a` to `v` has length `≤ t` (i.e. `d(a, v) ≤ t`). -/
def Within (a v : V) (t : ℕ) : Prop := ∃ p : G.Walk a v, p.length ≤ t

/-- One round of spreading: every burned vertex ignites its neighbours. -/
def spread (B : Finset V) : Finset V := B.biUnion (cnbr G)

/-- Burned set after lighting the sources `xs`, **most recent source first**: the source lit in
round `i` of a `k`-round process sits at position `k - i`.  Each round, the fire spreads, then the
new source is lit. -/
def burned : List V → Finset V
  | [] => ∅
  | x :: xs => insert x (spread G (burned xs))

/-- Legality: each new source is unburned when lit, unless every vertex is already burned
(then the round has no new source; any `x` encodes that, since it changes nothing). -/
def LegalSeq : List V → Prop
  | [] => True
  | x :: xs => (x ∉ spread G (burned G xs) ∨ ∀ u, u ∈ spread G (burned G xs)) ∧ LegalSeq xs

/-- A burning sequence: a legal sequence of sources after which every vertex is burned. -/
def IsBurningSeq (xs : List V) : Prop := LegalSeq G xs ∧ ∀ v, v ∈ burned G xs

/-- Burning number via the sequential process (Bonato–Janssen–Roshanbin). -/
noncomputable def seqBurningNumber : ℕ :=
  sInf {k | ∃ xs : List V, xs.length = k ∧ IsBurningSeq G xs}

/-- Burning number in GraphCalc's MIP form: sources `f 0, …, f (k-1)` (repeats allowed), the
source `f i` covering the ball of radius `i`. -/
noncomputable def mipBurningNumber : ℕ :=
  sInf {k | ∃ f : Fin k → V, ∀ v, ∃ i : Fin k, G.edist (f i) v ≤ (i : ℕ)}

variable {G}

theorem mem_spread {B : Finset V} {v : V} : v ∈ spread G B ↔ ∃ w ∈ B, v = w ∨ G.Adj w v := by
  simp [spread, cnbr]

theorem subset_spread (B : Finset V) : B ⊆ spread G B :=
  fun v hv => mem_spread.2 ⟨v, hv, Or.inl rfl⟩

theorem edist_le_iff_within {a v : V} {t : ℕ} : G.edist a v ≤ t ↔ Within G a v t := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top t) h)
    rw [← hp] at h
    exact ⟨p, by exact_mod_cast h⟩
  · rintro ⟨p, hp⟩
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)

/-- Peeling the last edge off a walk of length `≤ t + 1`. -/
theorem within_succ {a v : V} {t : ℕ} (h : Within G a v (t + 1)) :
    ∃ w, Within G a w t ∧ (v = w ∨ G.Adj w v) := by
  obtain ⟨p, hp⟩ := h
  have key : ∀ q : G.Walk v a, q.length ≤ t + 1 → ∃ w, Within G a w t ∧ (v = w ∨ G.Adj w v) := by
    intro q hq
    cases q with
    | nil => exact ⟨_, ⟨SimpleGraph.Walk.nil, by simp⟩, Or.inl rfl⟩
    | cons hadj r =>
      refine ⟨_, ⟨r.reverse, ?_⟩, Or.inr hadj.symm⟩
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hq ⊢
      omega
  exact key p.reverse (by simpa using hp)

/-- A vertex burned after the sources `xs` lies within distance `i` of the source `xs[i]`. -/
theorem exists_of_mem_burned : ∀ {xs : List V} {v : V}, v ∈ burned G xs →
    ∃ i, ∃ h : i < xs.length, Within G xs[i] v i
  | [], v, h => by simp [burned] at h
  | x :: xs, v, h => by
    rw [burned, mem_insert] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, SimpleGraph.Walk.nil, le_rfl⟩
    · obtain ⟨w, hw, hvw⟩ := mem_spread.1 h
      obtain ⟨i, hi, p, hp⟩ := exists_of_mem_burned hw
      refine ⟨i + 1, by simp; omega, ?_⟩
      simp only [List.getElem_cons_succ]
      rcases hvw with rfl | hadj
      · exact ⟨p, by omega⟩
      · exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩

/-- GraphCalc's MIP form implies the covering form: for each centre keep its largest radius. -/
theorem burns_of_fn {k : ℕ} (f : Fin k → V) (hf : ∀ v, ∃ i : Fin k, G.edist (f i) v ≤ (i : ℕ)) :
    Burns G k := by
  classical
  let ρ : V → ℕ := fun s => (univ.filter fun i : Fin k => f i = s).sup Fin.val
  have hle : ∀ i : Fin k, (i : ℕ) ≤ ρ (f i) := fun i =>
    Finset.le_sup (f := Fin.val) (Finset.mem_filter.2 ⟨mem_univ i, rfl⟩)
  have hatt : ∀ i : Fin k, ∃ j : Fin k, f j = f i ∧ (j : ℕ) = ρ (f i) := by
    intro i
    obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_sup (univ.filter fun j : Fin k => f j = f i)
      ⟨i, Finset.mem_filter.2 ⟨mem_univ i, rfl⟩⟩ Fin.val
    exact ⟨j, (Finset.mem_filter.1 hj).2, hj'.symm⟩
  refine ⟨univ.image f, ρ, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨i', -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    obtain ⟨j, hj, hj'⟩ := hatt i
    obtain ⟨j', hj2, hj2'⟩ := hatt i'
    have hjj : j = j' := Fin.ext (hj'.trans (hab.trans hj2'.symm))
    rw [← hj, ← hj2, hjj]
  · intro s hs
    obtain ⟨i, -, rfl⟩ := mem_image.1 hs
    obtain ⟨j, -, hj'⟩ := hatt i
    rw [← hj']
    exact j.isLt
  · intro v
    obtain ⟨i, hi⟩ := hf v
    exact ⟨f i, mem_image_of_mem _ (mem_univ _), hi.trans (by exact_mod_cast hle i)⟩

/-- **Covering ⇒ sequential.** A cover by balls of distinct radii `< k` yields a legal burning
sequence of exactly `k` rounds (the BJR greedy schedule: in the round where radius `r` is due,
light its centre if still unburned, otherwise any unburned vertex). -/
theorem exists_burningSeq [Nonempty V] {k : ℕ} (hk : Burns G k) :
    ∃ xs : List V, xs.length = k ∧ IsBurningSeq G xs := by
  classical
  obtain ⟨S, ρ, hinj, hlt, hcov⟩ := hk
  have key : ∀ j ≤ k, ∃ ys : List V, ys.length = j ∧ LegalSeq G ys ∧
      ∀ s ∈ S, ∀ v t, t + (k - j) ≤ ρ s → Within G s v t → v ∈ burned G ys := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], rfl, trivial, fun s hs v t ht _ => ?_⟩
      have := hlt s hs
      omega
    | succ j ih =>
      intro hj
      obtain ⟨ys, hlen, hleg, hcov'⟩ := ih (by omega)
      obtain ⟨x, hx, hxS⟩ : ∃ x : V, (x ∉ spread G (burned G ys) ∨
          ∀ u, u ∈ spread G (burned G ys)) ∧ ∀ s ∈ S, ρ s = k - (j + 1) →
            s ∉ spread G (burned G ys) → s = x := by
        by_cases h : ∃ s ∈ S, ρ s = k - (j + 1) ∧ s ∉ spread G (burned G ys)
        · obtain ⟨s₀, hs₀, hρ₀, hn₀⟩ := h
          exact ⟨s₀, Or.inl hn₀, fun s hs hρ' _ => hinj hs hs₀ (hρ'.trans hρ₀.symm)⟩
        · push Not at h
          by_cases h2 : ∃ u, u ∉ spread G (burned G ys)
          · obtain ⟨u, hu⟩ := h2
            exact ⟨u, Or.inl hu, fun s hs hρ' hn => absurd (h s hs hρ') hn⟩
          · push Not at h2
            exact ⟨Classical.arbitrary V, Or.inr h2, fun s _ _ hn => absurd (h2 s) hn⟩
      refine ⟨x :: ys, by simp [hlen], ⟨hx, hleg⟩, fun s hs v t ht hw => ?_⟩
      rw [burned, mem_insert]
      by_cases hρ : k - j ≤ ρ s
      · right
        cases t with
        | zero => exact subset_spread _ (hcov' s hs v 0 (by omega) hw)
        | succ t =>
          obtain ⟨w, hw', hvw⟩ := within_succ hw
          exact mem_spread.2 ⟨w, hcov' s hs w t (by omega) hw', hvw⟩
      · have ht0 : t = 0 := by omega
        have hρs : ρ s = k - (j + 1) := by omega
        subst ht0
        obtain ⟨p, hp⟩ := hw
        have hvs : s = v := SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (by omega)
        rw [← hvs]
        by_cases hsB : s ∈ spread G (burned G ys)
        · exact Or.inr hsB
        · exact Or.inl (hxS s hs hρs hsB)
  obtain ⟨ys, hlen, hleg, hfin⟩ := key k le_rfl
  refine ⟨ys, hlen, hleg, fun v => ?_⟩
  obtain ⟨s, hs, hd⟩ := hcov v
  exact hfin s hs v (ρ s) (by omega) (edist_le_iff_within.1 hd)

variable (G)

theorem burns_card : Burns G (Fintype.card V) := by
  simpa using burns_of_cover (G := G) (P := univ) (c := 0) (fun v => ⟨v, mem_univ v, by simp⟩)

theorem seq_nonempty : {k | ∃ xs : List V, xs.length = k ∧ IsBurningSeq G xs}.Nonempty := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, ?_⟩
    exact ⟨[], rfl, trivial, fun v => isEmptyElim v⟩
  · obtain ⟨xs, hlen, h⟩ := exists_burningSeq (burns_card G)
    refine ⟨xs.length, ?_⟩
    exact ⟨xs, rfl, h⟩

theorem seqBurningNumber_le_burningNumber : seqBurningNumber G ≤ burningNumber G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : (0 : ℕ) ∈ {k | ∃ xs : List V, xs.length = k ∧ IsBurningSeq G xs} :=
      ⟨[], rfl, trivial, fun v => isEmptyElim v⟩
    exact (Nat.sInf_le h0).trans (Nat.zero_le _)
  · have hb : burningNumber G ∈ {k | Burns G k} := Nat.sInf_mem ⟨_, burns_card G⟩
    obtain ⟨xs, hlen, h⟩ := exists_burningSeq hb
    calc seqBurningNumber G ≤ xs.length := Nat.sInf_le ⟨xs, rfl, h⟩
      _ = burningNumber G := hlen

/-- A burning sequence gives a solution of GraphCalc's MIP with as many rounds. -/
theorem mip_of_burningSeq {xs : List V} (h : IsBurningSeq G xs) :
    ∃ f : Fin xs.length → V, ∀ v, ∃ i : Fin xs.length, G.edist (f i) v ≤ (i : ℕ) := by
  refine ⟨fun i => xs[i], fun v => ?_⟩
  obtain ⟨i, hi, hw⟩ := exists_of_mem_burned (h.2 v)
  exact ⟨⟨i, hi⟩, edist_le_iff_within.2 hw⟩

theorem mipBurningNumber_le_seqBurningNumber : mipBurningNumber G ≤ seqBurningNumber G := by
  have hs : seqBurningNumber G ∈ {k | ∃ xs : List V, xs.length = k ∧ IsBurningSeq G xs} :=
    Nat.sInf_mem (seq_nonempty G)
  obtain ⟨xs, hlen, h⟩ := hs
  rw [← hlen]
  exact Nat.sInf_le (mip_of_burningSeq G h)

theorem burningNumber_le_mipBurningNumber : burningNumber G ≤ mipBurningNumber G := by
  obtain ⟨_, xs, -, h⟩ := seq_nonempty G
  have hm : mipBurningNumber G ∈
      {k | ∃ f : Fin k → V, ∀ v, ∃ i : Fin k, G.edist (f i) v ≤ (i : ℕ)} :=
    Nat.sInf_mem ⟨_, mip_of_burningSeq G h⟩
  obtain ⟨f, hf⟩ := hm
  exact Nat.sInf_le (burns_of_fn f hf)

/-- **Bonato–Janssen–Roshanbin.** The covering burning number equals the burning number of the
sequential process. -/
theorem burningNumber_eq_seqBurningNumber : burningNumber G = seqBurningNumber G :=
  le_antisymm ((burningNumber_le_mipBurningNumber G).trans (mipBurningNumber_le_seqBurningNumber G))
    (seqBurningNumber_le_burningNumber G)

/-- The covering burning number equals GraphCalc's MIP burning number. -/
theorem burningNumber_eq_mipBurningNumber : burningNumber G = mipBurningNumber G :=
  le_antisymm (burningNumber_le_mipBurningNumber G)
    ((mipBurningNumber_le_seqBurningNumber G).trans (seqBurningNumber_le_burningNumber G))

/-- `burning ≤ slater + 1` for regular graphs, for the sequential burning number. -/
theorem seqBurningNumber_le_slater_add_one {r : ℕ} (hr : G.IsRegularOfDegree r) :
    seqBurningNumber G ≤ slater G + 1 :=
  burningNumber_eq_seqBurningNumber G ▸ burningNumber_le_slater_add_one hr

end sequential

end LeanSpectral.BurningSlater
