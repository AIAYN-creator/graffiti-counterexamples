import LeanSpectral.GraphCalcDom

/-!
# AutoGraphForge narrow blocks: three new refutations

Found by the closed-form sweep `search/agf_degen/narrow.py` (connected members of the four narrow blocks,
`n ≤ 20 000`) and re-checked by exact brute force (`gc_brute.py`).

* `362e6355`  `(nontrivial ∧ claw_free ∧ triangle_free) ⇒ γ_oc ≤ (7/4)·γ_t`        on `P₂₀`:
  `γ_oc = 18 > 35/2 = (7/4)·10`.
* `fa7f6f9d`  `(nontrivial ∧ bipartite ∧ cograph) ⇒ Z₊ ≤ γ_r3`                    on `K₇,₇`:
  `Z₊ = 7 > 6 = γ_r3`  (positive-semidefinite zero forcing vs 3-rainbow domination).
* `2ebcc03f`  `(nontrivial ∧ bipartite ∧ cograph) ⇒ Z ≤ (2/3)·Z₂ + 16/3`           on `K₁,₁₆`:
  `Z = 15 > 44/3 ≥ (2/3)·Z₂ + 16/3` since `Z₂ ≤ 14`.

GraphCalc definitions (RandyRDavila/GraphCalc):
* total domination: every vertex has a neighbour in `S`;
* `k`-forcing: a blue vertex with at most `k` white neighbours turns them all blue; `Z = Z₁`;
* positive-semidefinite forcing: a blue `v` forces `w` if `w` is the only white neighbour of `v` in the
  white component of `w`;
* 3-rainbow (GraphCalc variant): each vertex gets at most one colour; an uncoloured vertex sees all
  three colours in its neighbourhood; weight = number of coloured vertices;
* `bipartite`: 2-colourable; `cograph`: no induced `P₄`; `triangle_free`: no `K₃`.

`K_{a,b}` is realised on `Fin (a + b)`: `i ~ j ↔ (i < a) ≠ (j < a)`.
-/

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace LeanSpectral.NarrowRefutations

open LeanSpectral.GraphCalcDom

section defs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def IsTriangleFree : Prop := ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c → False

def IsBipartite : Prop := ∃ c : V → Bool, ∀ u v, G.Adj u v → c u ≠ c v

/-- Cograph: no induced `P₄` (equivalent to GraphCalc's recursive complement test, Seinsche). -/
def IsCograph : Prop :=
  ∀ p q r s : V, G.Adj p q → G.Adj q r → G.Adj r s → ¬ G.Adj p r → ¬ G.Adj q s → ¬ G.Adj p s → False

def IsTotalDominating (S : Finset V) : Prop := ∀ v, ∃ u ∈ S, G.Adj v u

noncomputable def totalDominationNumber : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsTotalDominating G S}

/-- White neighbours of `v` with respect to the blue set `B`. -/
def whiteNbrs (B : Finset V) (v : V) : Finset V := (G.neighborFinset v).filter (· ∉ B)

/-- One round of `k`-forcing. -/
def forceStep (k : ℕ) (B : Finset V) : Finset V :=
  B ∪ univ.filter fun w => ∃ v ∈ B, G.Adj v w ∧ (whiteNbrs G B v).card ≤ k

noncomputable def kForcingNumber (k : ℕ) : ℕ :=
  sInf {c | ∃ S : Finset V, S.card = c ∧ ∃ t, (forceStep G k)^[t] S = univ}

/-- `w` and `u` are joined by a walk through white (non-`B`) vertices. -/
def WhiteReach (B : Finset V) (w u : V) : Prop := ∃ p : G.Walk w u, ∀ x ∈ p.support, x ∉ B

open Classical in
/-- One round of positive-semidefinite forcing. -/
noncomputable def psdStep (B : Finset V) : Finset V :=
  B ∪ univ.filter fun w => w ∉ B ∧ ∃ v ∈ B, G.Adj v w ∧
    ∀ u, u ∉ B → G.Adj v u → WhiteReach G B w u → u = w

noncomputable def psdForcingNumber : ℕ :=
  sInf {c | ∃ S : Finset V, S.card = c ∧ ∃ t, (psdStep G)^[t] S = univ}

/-- GraphCalc `k`-rainbow function: at most one colour per vertex; uncoloured vertices see every colour. -/
def IsRainbow (k : ℕ) (f : V → Option (Fin k)) : Prop :=
  ∀ v, f v = none → ∀ i : Fin k, ∃ u, G.Adj v u ∧ f u = some i

noncomputable def rainbowNumber (k : ℕ) : ℕ :=
  sInf {c | ∃ f : V → Option (Fin k), IsRainbow G k f ∧ (univ.filter fun v => f v ≠ none).card = c}

end defs

/-! ## Generic facts -/

section generic
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem forceStep_mono (k : ℕ) {S T : Finset V} (h : S ⊆ T) : forceStep G k S ⊆ forceStep G k T := by
  intro w hw
  simp only [forceStep, mem_union, mem_filter, mem_univ, true_and] at hw ⊢
  rcases hw with hw | ⟨v, hv, hvw, hc⟩
  · exact Or.inl (h hw)
  · refine Or.inr ⟨v, h hv, hvw, le_trans (card_le_card fun x hx => ?_) hc⟩
    simp only [whiteNbrs, mem_filter] at hx ⊢
    exact ⟨hx.1, fun hxS => hx.2 (h hxS)⟩

/-- A forcing process started inside a closed set `T` stays inside `T`. -/
theorem iterate_subset_of_closed (k : ℕ) {S T : Finset V} (hST : S ⊆ T) (hT : forceStep G k T ⊆ T)
    (t : ℕ) : (forceStep G k)^[t] S ⊆ T := by
  induction t with
  | zero => exact hST
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (forceStep_mono k ih).trans hT

theorem iterate_psd_fixed {S : Finset V} (h : psdStep G S = S) (t : ℕ) : (psdStep G)^[t] S = S := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, h]

end generic

/-! ## `K_{a,b}` on `Fin (a + b)` -/

/-- The complete bipartite graph `K_{a,b}` with parts `{i < a}` and `{i ≥ a}`. -/
def cbg (a b : ℕ) : SimpleGraph (Fin (a + b)) where
  Adj i j := decide (i.val < a) ≠ decide (j.val < a)
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (a b : ℕ) : DecidableRel (cbg a b).Adj := fun i j =>
  inferInstanceAs (Decidable (decide (i.val < a) ≠ decide (j.val < a)))

theorem cbg_adj {a b : ℕ} {i j : Fin (a + b)} : (cbg a b).Adj i j ↔ (i.val < a ↔ ¬ j.val < a) := by
  show decide (i.val < a) ≠ decide (j.val < a) ↔ _
  by_cases hi : i.val < a <;> by_cases hj : j.val < a <;> simp [hi, hj]

theorem cbg_bipartite (a b : ℕ) : IsBipartite (cbg a b) := ⟨fun i => decide (i.val < a), fun _ _ h => h⟩

theorem cbg_cograph (a b : ℕ) : IsCograph (cbg a b) := by
  intro p q r s hpq hqr hrs _ _ hps
  rw [cbg_adj] at hpq hqr hrs hps
  tauto

theorem cbg_nontrivial {a b : ℕ} (h : 2 ≤ a + b) : IsNontrivial (cbg a b) := by
  simpa [IsNontrivial] using h

/-! ## `362e6355` on `P₂₀` -/

section P20

theorem pathGraph_triangleFree (n : ℕ) : IsTriangleFree (pathGraph n) := by
  intro a b c hab hbc hac
  rw [pathGraph_adj] at hab hbc hac
  omega

def S20 : Finset (Fin 20) := univ.filter fun v => v ≠ 9 ∧ v ≠ 10

theorem S20_card : S20.card = 18 := by decide +kernel

theorem S20_dom : IsDominating (pathGraph 20) S20 := by
  have h : ∀ v : Fin 20, v ∈ S20 ∨ ∃ u ∈ S20, v.val + 1 = u.val ∨ u.val + 1 = v.val := by
    decide +kernel
  intro v
  rcases h v with h | ⟨u, hu, hvu⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, hu, pathGraph_adj.2 hvu⟩

theorem S20_conn : ((pathGraph 20).induce {v | v ∉ S20}).Connected := by
  have hmem : ∀ v : Fin 20, v ∉ S20 → v.val = 9 ∨ v.val = 10 := by decide +kernel
  have h9 : (9 : Fin 20) ∉ S20 := by decide +kernel
  have : Nonempty {v | v ∉ S20} := ⟨⟨9, h9⟩⟩
  refine ⟨fun x y => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]
  · apply Adj.reachable
    show (pathGraph 20).Adj x.1 y.1
    rw [pathGraph_adj]
    have hx := hmem x.1 x.2
    have hy := hmem y.1 y.2
    have hne : x.1.val ≠ y.1.val := fun h => hxy (Subtype.ext (Fin.ext h))
    omega

/-- **`γ_oc(P₂₀) = 18`.** -/
theorem outerConnected_P20 : outerConnectedNumber (pathGraph 20) = 18 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S20, S20_card, S20_dom, S20_conn⟩
  · exact le_csInf ⟨_, S20, S20_card, S20_dom, S20_conn⟩ fun k ⟨S, hk, hS, hc⟩ => by
      have := path_outer_card hS hc
      omega

/-- Witness: `{v : v mod 4 ∈ {1, 2}}`, 10 vertices. -/
def T20 : Finset (Fin 20) := univ.filter fun v => v.val % 4 = 1 ∨ v.val % 4 = 2

theorem totalDomination_P20_le : totalDominationNumber (pathGraph 20) ≤ 10 := by
  have hc : T20.card = 10 := by decide +kernel
  have h : ∀ v : Fin 20, ∃ u ∈ T20, v.val + 1 = u.val ∨ u.val + 1 = v.val := by decide +kernel
  refine Nat.sInf_le ⟨T20, hc, fun v => ?_⟩
  obtain ⟨u, hu, hvu⟩ := h v
  exact ⟨u, hu, pathGraph_adj.2 hvu⟩

theorem refute_362e6355 :
    (7 / 4 : ℚ) * totalDominationNumber (pathGraph 20) < outerConnectedNumber (pathGraph 20) := by
  rw [outerConnected_P20]
  have : (totalDominationNumber (pathGraph 20) : ℚ) ≤ 10 := by exact_mod_cast totalDomination_P20_le
  push_cast
  linarith

/-- `362e6355`: `(nontrivial ∧ claw_free ∧ triangle_free) ⇒ γ_oc ≤ (7/4)·γ_t` fails on `P₂₀`. -/
theorem refutes_362e6355 : IsNontrivial (pathGraph 20) ∧ IsClawFree (pathGraph 20) ∧
    IsTriangleFree (pathGraph 20) ∧
    ¬ ((outerConnectedNumber (pathGraph 20) : ℚ) ≤ 7 / 4 * totalDominationNumber (pathGraph 20)) :=
  ⟨by simp [IsNontrivial], pathGraph_clawFree 20, pathGraph_triangleFree 20, not_le.2 refute_362e6355⟩

end P20

/-! ## `fa7f6f9d` on `K₇,₇` -/

section K77

abbrev K77 : SimpleGraph (Fin 14) := cbg 7 7

/-- Rainbow witness: colours `0,1,2` on `{0,1,2}` and on `{7,8,9}`. -/
def rb (x : Fin 14) : Option (Fin 3) :=
  if h : x.val < 3 then some ⟨x.val, h⟩ else
  if h' : 7 ≤ x.val ∧ x.val < 10 then some ⟨x.val - 7, by omega⟩ else none

theorem rainbow3_K77_le : rainbowNumber K77 3 ≤ 6 := by
  have h1 : IsRainbow K77 3 rb := by
    intro v hv i
    have : ∀ v : Fin 14, rb v = none → ∀ i : Fin 3, ∃ u : Fin 14,
        (decide (v.val < 7) ≠ decide (u.val < 7)) ∧ rb u = some i := by decide +kernel
    exact this v hv i
  have h2 : (univ.filter fun v => rb v ≠ none).card = 6 := by decide +kernel
  exact Nat.sInf_le ⟨rb, h1, h2⟩

/-- Any blue set of at most `6` vertices of `K₇,₇` is a fixed point of psd forcing. -/
theorem psdStep_K77_fixed {S : Finset (Fin 14)} (hS : S.card ≤ 6) : psdStep K77 S = S := by
  classical
  apply Finset.Subset.antisymm _ subset_union_left
  intro w hw
  simp only [mem_union, mem_filter, mem_univ, true_and] at hw
  rcases hw with hw | ⟨hwS, v, hvS, hvw, hall⟩
  · exact hw
  exfalso
  rw [cbg_adj] at hvw
  -- the side of `w` (which is opposite to `v`) contains another white vertex `u`,
  -- and the side of `v` contains a white vertex `x`
  have side : ∀ P : Fin 14 → Prop, [DecidablePred P] → (univ.filter P).card = 7 → ∀ y ∈ S, ¬ P y →
      ∀ z, P z → z ∉ S → ∃ u, P u ∧ u ∉ S ∧ u ≠ z := by
    intro P _ hP y hy hny z hz hzS
    by_contra hno
    push Not at hno
    have hsub : (univ.filter P).erase z ⊆ S.filter P := by
      intro u hu
      rw [mem_erase, mem_filter] at hu
      rw [mem_filter]
      by_contra hu'
      exact hu.1 (hno u hu.2.2 (fun h => hu' ⟨h, hu.2.2⟩))
    have h1 := card_le_card hsub
    rw [card_erase_of_mem (by simpa using hz), hP] at h1
    have h2 : (S.filter P).card + (S.filter fun x => ¬ P x).card = S.card :=
      card_filter_add_card_filter_not _
    have h3 : 1 ≤ (S.filter fun x => ¬ P x).card := card_pos.2 ⟨y, mem_filter.2 ⟨hy, hny⟩⟩
    omega
  have nonempt : ∀ P : Fin 14 → Prop, [DecidablePred P] → (univ.filter P).card = 7 →
      ∃ x, P x ∧ x ∉ S := by
    intro P _ hP
    by_contra hno
    push Not at hno
    have : univ.filter P ⊆ S := fun x hx => hno x (mem_filter.1 hx).2
    have := card_le_card this
    omega
  have hA : (univ.filter fun x : Fin 14 => x.val < 7).card = 7 := by decide +kernel
  have hB : (univ.filter fun x : Fin 14 => ¬ x.val < 7).card = 7 := by decide +kernel
  by_cases hv : v.val < 7
  · have hw7 : ¬ w.val < 7 := hvw.1 hv
    obtain ⟨u, hu, huS, huw⟩ := side (fun x => ¬ x.val < 7) hB v hvS (by simpa using hv) w hw7 hwS
    obtain ⟨x, hx, hxS⟩ := nonempt (fun x => x.val < 7) hA
    have hwx : K77.Adj w x := cbg_adj.2 (by omega)
    have hxu : K77.Adj x u := cbg_adj.2 (by omega)
    refine huw (hall u huS (cbg_adj.2 (by omega)) ⟨(Walk.cons hwx (Walk.cons hxu Walk.nil)), ?_⟩)
    intro y hy
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · have hw7 : w.val < 7 := by by_contra h; exact hv (hvw.2 h)
    obtain ⟨u, hu, huS, huw⟩ := side (fun x => x.val < 7) hA v hvS hv w hw7 hwS
    obtain ⟨x, hx, hxS⟩ := nonempt (fun x => ¬ x.val < 7) hB
    have hwx : K77.Adj w x := cbg_adj.2 (by omega)
    have hxu : K77.Adj x u := cbg_adj.2 (by omega)
    refine huw (hall u huS (cbg_adj.2 (by omega)) ⟨(Walk.cons hwx (Walk.cons hxu Walk.nil)), ?_⟩)
    intro y hy
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> assumption

/-- **`Z₊(K₇,₇) ≥ 7`.** -/
theorem psd_K77_ge : 7 ≤ psdForcingNumber K77 := by
  refine le_csInf ⟨14, univ, by simp, 0, rfl⟩ fun c ⟨S, hc, t, ht⟩ => ?_
  by_contra hlt
  have h6 : S.card ≤ 6 := by omega
  rw [iterate_psd_fixed (psdStep_K77_fixed h6)] at ht
  have := congrArg Finset.card ht
  simp at this
  omega

theorem refute_fa7f6f9d : (rainbowNumber K77 3 : ℚ) < psdForcingNumber K77 := by
  have h1 := rainbow3_K77_le
  have h2 := psd_K77_ge
  exact_mod_cast (show rainbowNumber K77 3 < psdForcingNumber K77 by omega)

/-- `fa7f6f9d`: `(nontrivial ∧ bipartite ∧ cograph) ⇒ Z₊ ≤ γ_r3` fails on `K₇,₇`. -/
theorem refutes_fa7f6f9d : IsNontrivial K77 ∧ IsBipartite K77 ∧ IsCograph K77 ∧
    ¬ ((psdForcingNumber K77 : ℚ) ≤ rainbowNumber K77 3) :=
  ⟨cbg_nontrivial (by norm_num), cbg_bipartite 7 7, cbg_cograph 7 7, not_le.2 refute_fa7f6f9d⟩

end K77

/-! ## `2ebcc03f` on the star `K₁,₁₆` -/

section star

abbrev K116 : SimpleGraph (Fin 17) := cbg 1 16

/-- **`Z(K₁,₁₆) ≥ 15`**: from at most `14` blue vertices, `T = S ∪ {centre}` is closed (the centre
sees `≥ 2` white leaves, a leaf only sees the centre). -/
theorem zf_star_ge : 15 ≤ kForcingNumber K116 1 := by
  refine le_csInf ⟨17, univ, by simp, 0, rfl⟩ fun c ⟨S, hc, t, ht⟩ => ?_
  by_contra hlt
  set T := insert (0 : Fin 17) S with hT
  have hTc : T.card ≤ 15 := (card_insert_le _ _).trans (by omega)
  have hclosed : forceStep K116 1 T ⊆ T := by
    intro w hw
    simp only [forceStep, mem_union, mem_filter, mem_univ, true_and] at hw
    rcases hw with hw | ⟨v, hvT, hvw, hcard⟩
    · exact hw
    by_contra hwT
    rw [cbg_adj] at hvw
    have hw0 : w ≠ 0 := fun h => hwT (h ▸ mem_insert_self _ _)
    have hv0 : v = 0 := by
      have : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
      ext; omega
    subst hv0
    -- every white vertex is a white neighbour of the centre
    have hsub : univ.filter (· ∉ T) ⊆ whiteNbrs K116 T 0 := by
      intro x hx
      rw [mem_filter] at hx
      have hx0 : x ≠ 0 := fun h => hx.2 (h ▸ mem_insert_self _ _)
      simp only [whiteNbrs, mem_filter, mem_neighborFinset, cbg_adj]
      refine ⟨⟨fun _ => ?_, fun _ => by simp⟩, hx.2⟩
      have : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
      omega
    have h1 := card_le_card hsub
    have h2 : (univ.filter (· ∉ T)).card + T.card = 17 := by
      have he : univ.filter (· ∉ T) = Tᶜ := by ext; simp
      rw [he, card_compl, Fintype.card_fin]
      have := card_le_univ T
      simp only [Fintype.card_fin] at this
      omega
    omega
  have hsub := iterate_subset_of_closed 1 (subset_insert _ _) hclosed t
  rw [ht] at hsub
  have := card_le_card hsub
  rw [card_univ, Fintype.card_fin, ← hT] at this
  omega

/-- Witness for `Z₂(K₁,₁₆) ≤ 14`: the leaves `3, …, 16`. -/
def Z2set : Finset (Fin 17) := univ.filter fun v => 3 ≤ v.val

theorem zf2_star_le : kForcingNumber K116 2 ≤ 14 := by
  have hc : Z2set.card = 14 := by decide +kernel
  have ht : (forceStep K116 2)^[2] Z2set = univ := by decide +kernel
  exact Nat.sInf_le ⟨Z2set, hc, 2, ht⟩

theorem refute_2ebcc03f :
    (2 / 3 : ℚ) * kForcingNumber K116 2 + 16 / 3 < kForcingNumber K116 1 := by
  have h1 : (kForcingNumber K116 2 : ℚ) ≤ 14 := by exact_mod_cast zf2_star_le
  have h2 : (15 : ℚ) ≤ kForcingNumber K116 1 := by exact_mod_cast zf_star_ge
  linarith

/-- `2ebcc03f`: `(nontrivial ∧ bipartite ∧ cograph) ⇒ Z ≤ (2/3)·Z₂ + 16/3` fails on `K₁,₁₆`
(`Z = zero_forcing_number = kForcingNumber · 1`, `Z₂ = two_forcing_number`). -/
theorem refutes_2ebcc03f : IsNontrivial K116 ∧ IsBipartite K116 ∧ IsCograph K116 ∧
    ¬ ((kForcingNumber K116 1 : ℚ) ≤ 2 / 3 * kForcingNumber K116 2 + 16 / 3) :=
  ⟨cbg_nontrivial (by norm_num), cbg_bipartite 1 16, cbg_cograph 1 16, not_le.2 refute_2ebcc03f⟩

end star

end LeanSpectral.NarrowRefutations
