/-
  Formal Lean 4 certificate refuting AutoGraphForge conjecture [08b5d6b0]:
    ((nontrivial) /\ (claw_free)) => vertex_clique_cover_number <= (3 * radius)

  Witness: Line graph L(K_9) (n = 36, m = 252):
    - Nontrivial (36 >= 2) and claw-free (line graph of K_9).
    - Radius <= 2: center (0,1) reaches every other edge in at most 2 steps.
    - Vertex clique cover number >= 7: every clique of L(K_9) is either a star
      at a vertex of K_9 or a triangle (<= 3 edges). With s stars and 6 - s
      triangles (s <= 6), at most 3*(6 - s) edges inside the >= 9 - s uncovered
      vertices can be covered, whereas (9 - s)*(8 - s)/2 > 3*(6 - s) for all s <= 6.
    - Violation: theta(L(K_9)) >= 7 > 3 * 2 = 6.
-/

namespace GraffitiLean.AGF_LineK9

structure Edge9 where
  a : Fin 9
  b : Fin 9
  hab : a.val < b.val
  deriving DecidableEq

def adj (e1 e2 : Edge9) : Bool :=
  (e1 != e2) &&
    (e1.a == e2.a || e1.a == e2.b || e1.b == e2.a || e1.b == e2.b)

theorem adj_symm (e1 e2 : Edge9) : adj e1 e2 = adj e2 e1 := by
  by_cases h : e1 = e2
  · subst h; rfl
  · have h1 : (e1 != e2) = true := bne_iff_ne.mpr h
    have h2 : (e2 != e1) = true := bne_iff_ne.mpr (Ne.symm h)
    simp only [adj, h1, h2, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl h.symm))
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inl (Or.inl (Or.inr h.symm))
      · exact Or.inr h.symm
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl h.symm))
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inl (Or.inl (Or.inr h.symm))
      · exact Or.inr h.symm

theorem nontrivial : ∃ e1 e2 : Edge9, e1 ≠ e2 :=
  ⟨⟨0, 1, by omega⟩, ⟨0, 2, by omega⟩, by intro h; cases h⟩

private def hasVertex (e : Edge9) (v : Fin 9) : Bool :=
  e.a == v || e.b == v

private theorem adj_iff_share (e1 e2 : Edge9) (hne : e1 ≠ e2) :
    adj e1 e2 = true ↔ ∃ v : Fin 9, hasVertex e1 v = true ∧ hasVertex e2 v = true := by
  have hb : (e1 != e2) = true := bne_iff_ne.mpr hne
  simp only [adj, hb, Bool.true_and, hasVertex, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    rcases h with ((h | h) | h) | h
    · exact ⟨e1.a, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨e1.a, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨e1.b, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨e1.b, Or.inr rfl, Or.inr h.symm⟩
  · rintro ⟨v, h1, h2⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; left; left; exact h1.trans h2.symm
    · left; left; right; exact h1.trans h2.symm
    · left; right; exact h1.trans h2.symm
    · right; exact h1.trans h2.symm

/-- L(K_9) is claw-free: among any 3 neighbors of c, two share an endpoint of c. -/
theorem claw_free (c x y z : Edge9)
    (hcx : adj c x = true) (hcy : adj c y = true) (hcz : adj c z = true)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    adj x y = true ∨ adj y z = true ∨ adj x z = true := by
  have hx : hasVertex x c.a = true ∨ hasVertex x c.b = true := by
    simp only [adj, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcx
    rcases hcx.2 with ((h | h) | h) | h <;> simp [hasVertex, h]
  have hy : hasVertex y c.a = true ∨ hasVertex y c.b = true := by
    simp only [adj, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcy
    rcases hcy.2 with ((h | h) | h) | h <;> simp [hasVertex, h]
  have hz : hasVertex z c.a = true ∨ hasVertex z c.b = true := by
    simp only [adj, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcz
    rcases hcz.2 with ((h | h) | h) | h <;> simp [hasVertex, h]
  rcases hx with hxa | hxb <;> rcases hy with hya | hyb <;> rcases hz with hza | hzb
  · left; exact (adj_iff_share x y hxy).mpr ⟨c.a, hxa, hya⟩
  · left; exact (adj_iff_share x y hxy).mpr ⟨c.a, hxa, hya⟩
  · right; right; exact (adj_iff_share x z hxz).mpr ⟨c.a, hxa, hza⟩
  · right; left; exact (adj_iff_share y z hyz).mpr ⟨c.b, hyb, hzb⟩
  · right; left; exact (adj_iff_share y z hyz).mpr ⟨c.a, hya, hza⟩
  · right; right; exact (adj_iff_share x z hxz).mpr ⟨c.b, hxb, hzb⟩
  · left; exact (adj_iff_share x y hxy).mpr ⟨c.b, hxb, hyb⟩
  · left; exact (adj_iff_share x y hxy).mpr ⟨c.b, hxb, hyb⟩

/-- L(K_9) has radius <= 2 (witnessed by center (0,1)). -/
theorem radius_le_2 :
    let c : Edge9 := ⟨0, 1, by omega⟩
    ∀ e : Edge9, e = c ∨ adj c e = true ∨ ∃ m : Edge9, adj c m = true ∧ adj m e = true := by
  intro c e
  by_cases hec : e = c
  · exact Or.inl hec
  · by_cases h0 : e.a = 0 ∨ e.a = 1 ∨ e.b = 0 ∨ e.b = 1
    · right; left
      have hne : c ≠ e := Ne.symm hec
      rw [adj_iff_share c e hne]
      rcases h0 with h | h | h | h
      · exact ⟨0, by simp [hasVertex, c], by simp [hasVertex, h]⟩
      · exact ⟨1, by simp [hasVertex, c], by simp [hasVertex, h]⟩
      · exact ⟨0, by simp [hasVertex, c], by simp [hasVertex, h]⟩
      · exact ⟨1, by simp [hasVertex, c], by simp [hasVertex, h]⟩
    · right; right
      have ha2 : 2 ≤ e.a.val := by
        have h1 : e.a ≠ 0 := fun h => h0 (Or.inl h)
        have h2 : e.a ≠ 1 := fun h => h0 (Or.inr (Or.inl h))
        omega
      let m : Edge9 := ⟨0, e.a, by omega⟩
      have hcm : c ≠ m := by
        intro h
        have := congrArg (fun x : Edge9 => x.b.val) h
        simp [c, m] at this
        omega
      have hme : m ≠ e := by
        intro h
        have := congrArg (fun x : Edge9 => x.a.val) h
        simp [m] at this
        omega
      refine ⟨m, (adj_iff_share c m hcm).mpr ⟨0, by simp [hasVertex, c], by simp [hasVertex, m]⟩,
                 (adj_iff_share m e hme).mpr ⟨e.a, by simp [hasVertex, m], by simp [hasVertex]⟩⟩

def allEdges9 : List Edge9 :=
  (List.finRange 9).flatMap fun a =>
    (List.finRange 9).filterMap fun b =>
      if h : a.val < b.val then some ⟨a, b, h⟩ else none

private theorem mem_allEdges9 (e : Edge9) : e ∈ allEdges9 := by
  simp only [allEdges9, List.mem_flatMap, List.mem_filterMap]
  refine ⟨e.a, List.mem_finRange e.a, e.b, List.mem_finRange e.b, ?_⟩
  simp [e.hab]

private theorem nodup_allEdges9 : allEdges9.Nodup := by
  decide

private theorem edge9_ext {e1 e2 : Edge9} (ha : e1.a = e2.a) (hb : e1.b = e2.b) : e1 = e2 := by
  cases e1; cases e2; simp at ha hb; subst ha; subst hb; rfl

/-- If a list of pairwise adjacent distinct Edge9s is not contained in any star at a single
    vertex of Fin 9, then it has length <= 3. -/
private theorem non_star_clique_le_3 (L : List Edge9)
    (hnodup : L.Nodup)
    (hclique : ∀ e1 ∈ L, ∀ e2 ∈ L, e1 = e2 ∨ adj e1 e2 = true)
    (hnostar : ∀ v : Fin 9, ∃ e ∈ L, hasVertex e v = false) :
    L.length ≤ 3 := by
  by_cases hlen : L.length ≤ 3
  · exact hlen
  · exfalso
    have h4 : 4 ≤ L.length := by omega
    match L, hnodup, hclique, hnostar, h4 with
    | e1 :: e2 :: e3 :: e4 :: rest, hnd, hcl, hns, _ =>
      have h12 : e1 ≠ e2 := by
        intro h; subst h; simp [List.nodup_cons] at hnd
      have hadj12 : adj e1 e2 = true := by
        rcases hcl e1 (by simp) e2 (by simp) with h | h
        · exact absurd h h12
        · exact h
      obtain ⟨w, hw1, hw2⟩ := (adj_iff_share e1 e2 h12).mp hadj12
      obtain ⟨e_no, he_no_mem, hnw⟩ := hns w
      have hne1 : e_no ≠ e1 := fun h => by subst h; simp [hw1] at hnw
      have hne2 : e_no ≠ e2 := fun h => by subst h; simp [hw2] at hnw
      have hadj_no1 : adj e_no e1 = true := by
        rcases hcl e_no he_no_mem e1 (by simp) with h | h
        · exact absurd h hne1
        · exact h
      have hadj_no2 : adj e_no e2 = true := by
        rcases hcl e_no he_no_mem e2 (by simp) with h | h
        · exact absurd h hne2
        · exact h
      obtain ⟨u, hu_no, hu1⟩ := (adj_iff_share e_no e1 hne1).mp hadj_no1
      obtain ⟨v, hv_no, hv2⟩ := (adj_iff_share e_no e2 hne2).mp hadj_no2
      -- e_no does not contain w, so u ≠ w and v ≠ w.
      have huw : u ≠ w := fun h => by subst h; simp [hu_no] at hnw
      have hvw : v ≠ w := fun h => by subst h; simp [hv_no] at hnw
      -- u is the other vertex of e1, v is the other vertex of e2; and u ≠ v since e1 ≠ e2!
      have huv : u ≠ v := by
        intro h; subst h
        apply h12
        simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at hw1 hw2 hu1 hv2
        have h1ab := e1.hab; have h2ab := e2.hab
        rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2 <;>
        rcases hu1 with h3 | h3 <;> rcases hv2 with h4 | h4 <;>
        (have ha1 := congrArg Fin.val h1; have ha2 := congrArg Fin.val h2;
         have ha3 := congrArg Fin.val h3; have ha4 := congrArg Fin.val h4;
         have huw' : u.val ≠ w.val := fun hh => huw (Fin.ext hh);
         apply edge9_ext <;> exact Fin.ext (by omega))
      -- Now e_no must have endpoints {u, v}.
      -- Any e ∈ {e1, e2, e3, e4} must share a vertex with e1={w,u}, e2={w,v}, and e_no={u,v},
      -- which forces e's endpoints to be a 2-subset of {w, u, v}!
      have hsub3 : ∀ e ∈ [e1, e2, e3, e4],
          (e.a = w ∨ e.a = u ∨ e.a = v) ∧ (e.b = w ∨ e.b = u ∨ e.b = v) := by
        intro e he
        have he_mem : e ∈ e1 :: e2 :: e3 :: e4 :: rest := by
          simp at he; rcases he with rfl | rfl | rfl | rfl <;> simp
        have hc1 := hcl e he_mem e1 (by simp)
        have hc2 := hcl e he_mem e2 (by simp)
        have hcno := hcl e he_mem e_no he_no_mem
        -- Each of e1, e2, e_no shares a vertex with e (either by equality or adj)
        have s1 : hasVertex e w = true ∨ hasVertex e u = true := by
          rcases hc1 with rfl | hadj
          · left; exact hw1
          · obtain ⟨z, hz1, hz2⟩ := (adj_iff_share e e1 (fun h => by subst h; simp [adj] at hadj)).mp hadj
            simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at hw1 hu1 hz1 hz2 ⊢
            rcases hz2 with rfl | rfl <;> rcases hw1 with h | h <;> rcases hu1 with h' | h'
            all_goals (try exact absurd (h'.symm.trans h) huw)
            all_goals (try (rw [h] at hz1; exact Or.inl hz1))
            all_goals (try (rw [h'] at hz1; exact Or.inr hz1))
        have s2 : hasVertex e w = true ∨ hasVertex e v = true := by
          rcases hc2 with rfl | hadj
          · left; exact hw2
          · obtain ⟨z, hz1, hz2⟩ := (adj_iff_share e e2 (fun h => by subst h; simp [adj] at hadj)).mp hadj
            simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at hw2 hv2 hz1 hz2 ⊢
            rcases hz2 with rfl | rfl <;> rcases hw2 with h | h <;> rcases hv2 with h' | h'
            all_goals (try exact absurd (h'.symm.trans h) hvw)
            all_goals (try (rw [h] at hz1; exact Or.inl hz1))
            all_goals (try (rw [h'] at hz1; exact Or.inr hz1))
        have s3 : hasVertex e u = true ∨ hasVertex e v = true := by
          rcases hcno with rfl | hadj
          · left; exact hu_no
          · obtain ⟨z, hz1, hz2⟩ := (adj_iff_share e e_no (fun h => by subst h; simp [adj] at hadj)).mp hadj
            simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at hu_no hv_no hz1 hz2 ⊢
            rcases hz2 with rfl | rfl <;> rcases hu_no with h | h <;> rcases hv_no with h' | h'
            all_goals (try exact absurd (h.symm.trans h') huv)
            all_goals (try (rw [h] at hz1; exact Or.inl hz1))
            all_goals (try (rw [h'] at hz1; exact Or.inr hz1))
        -- With e.a ≠ e.b, s1, s2, s3 force both e.a, e.b ∈ {w, u, v}
        simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at s1 s2 s3
        have hab := e.hab
        rcases s1 with (h1 | h1) | (h1 | h1) <;>
        rcases s2 with (h2 | h2) | (h2 | h2) <;>
        rcases s3 with (h3 | h3) | (h3 | h3) <;>
        exact ⟨by omega, by omega⟩
      -- Wait: 4 distinct edges cannot all have both endpoints in {w, u, v} (at most 3 pairs)!
      have h1_in := hsub3 e1 (by simp)
      have h2_in := hsub3 e2 (by simp)
      have h3_in := hsub3 e3 (by simp)
      have h4_in := hsub3 e4 (by simp)
      have hnd4 : [e1, e2, e3, e4].Nodup := by
        simp only [List.nodup_cons] at hnd ⊢
        refine ⟨fun h => hnd.1 (by simp at h; rcases h with rfl | rfl | rfl <;> simp),
                fun h => hnd.2.1 (by simp at h; rcases h with rfl | rfl <;> simp),
                fun h => hnd.2.2.1 (by simp at h; subst h; simp),
                by simp⟩
      -- Even simpler: e1, e2, e3, e4 ∈ {e | e.a, e.b ∈ {w,u,v}} which has <= 3 elements.
      have hne13 : e1 ≠ e3 := fun h => by subst h; simp at hnd4
      have hne14 : e1 ≠ e4 := fun h => by subst h; simp at hnd4
      have hne23 : e2 ≠ e3 := fun h => by subst h; simp at hnd4
      have hne24 : e2 ≠ e4 := fun h => by subst h; simp at hnd4
      have hne34 : e3 ≠ e4 := fun h => by subst h; simp at hnd4
      have d12 : e1.a.val ≠ e2.a.val ∨ e1.b.val ≠ e2.b.val := by
        by_cases ha : e1.a = e2.a
        · right; intro hb; exact h12 (edge9_ext ha (Fin.ext hb))
        · left; intro ha'; exact ha (Fin.ext ha')
      have d13 : e1.a.val ≠ e3.a.val ∨ e1.b.val ≠ e3.b.val := by
        by_cases ha : e1.a = e3.a
        · right; intro hb; exact hne13 (edge9_ext ha (Fin.ext hb))
        · left; intro ha'; exact ha (Fin.ext ha')
      have d14 : e1.a.val ≠ e4.a.val ∨ e1.b.val ≠ e4.b.val := by
        by_cases ha : e1.a = e4.a
        · right; intro hb; exact hne14 (edge9_ext ha (Fin.ext hb))
        · left; intro ha'; exact ha (Fin.ext ha')
      have d23 : e2.a.val ≠ e3.a.val ∨ e2.b.val ≠ e3.b.val := by
        by_cases ha : e2.a = e3.a
        · right; intro hb; exact hne23 (edge9_ext ha (Fin.ext hb))
        · left; intro ha'; exact ha (Fin.ext ha')
      have d24 : e2.a.val ≠ e4.a.val ∨ e2.b.val ≠ e4.b.val := by
        by_cases ha : e2.a = e4.a
        · right; intro hb; exact hne24 (edge9_ext ha (Fin.ext hb))
        · left; intro ha'; exact ha (Fin.ext ha')
      have d34 : e3.a.val ≠ e4.a.val ∨ e3.b.val ≠ e4.b.val := by
        by_cases ha : e3.a = e4.a
        · right; intro hb; exact hne34 (edge9_ext ha (Fin.ext hb))
        · left; intro ha'; exact ha (Fin.ext ha')
      have h1ab := e1.hab; have h2ab := e2.hab; have h3ab := e3.hab; have h4ab := e4.hab
      rcases h1_in with ⟨h1a, h1b⟩
      rcases h2_in with ⟨h2a, h2b⟩
      rcases h3_in with ⟨h3a, h3b⟩
      rcases h4_in with ⟨h4a, h4b⟩
      omega

private theorem sum_filter_cons_ge {α : Type} (K : List (Fin 6)) (a : α) (t : List α) (f : α → Fin 6) :
    (K.map (fun k => (t.filter (fun x => f x == k)).length)).sum ≤
    (K.map (fun k => ((a :: t).filter (fun x => f x == k)).length)).sum := by
  induction K with
  | nil => simp
  | cons k' ks' ih =>
    simp only [List.map_cons, List.sum_cons]
    have hk : (t.filter (fun x => f x == k')).length ≤
        ((a :: t).filter (fun x => f x == k')).length := by
      simp only [List.filter_cons]
      cases f a == k' <;> simp
    omega

private theorem sum_filter_le {α : Type} (L : List α) (K : List (Fin 6)) (f : α → Fin 6)
    (hsub : ∀ x ∈ L, f x ∈ K) :
    L.length ≤ (K.map (fun k => (L.filter (fun x => f x == k)).length)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hat : ∀ x ∈ t, f x ∈ K := fun x hx => hsub x (by simp [hx])
    have ih' := ih hat
    have haK : f a ∈ K := hsub a (by simp)
    have hsplit : (K.map (fun k => ((a :: t).filter (fun x => f x == k)).length)).sum ≥
                  (K.map (fun k => (t.filter (fun x => f x == k)).length)).sum + 1 := by
      clear ih ih' hat hsub
      induction K with
      | nil => simp at haK
      | cons k ks ihk =>
        simp only [List.mem_cons] at haK
        simp only [List.map_cons, List.sum_cons]
        have hk_eq : ((a :: t).filter (fun x => f x == k)).length =
            if (f a == k) = true then (t.filter (fun x => f x == k)).length + 1
            else (t.filter (fun x => f x == k)).length := by
          simp only [List.filter_cons]
          cases f a == k <;> simp
        rw [hk_eq]
        cases hfk : (f a == k)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hmem : f a ∈ ks := by
            rcases haK with rfl | h
            · simp at hfk
            · exact h
          have := ihk hmem
          have hle := sum_filter_cons_ge ks a t f
          omega
        · simp only [↓reduceIte]
          have hle := sum_filter_cons_ge ks a t f
          omega
    simp only [List.length_cons]
    omega

private theorem nodup_subset_length_le {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (by simp)
    have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hle := ih (l2.erase a) hnd.2 hsub_t
    have herase : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private def pairsOfVerts : List (Fin 9) → List Edge9
  | [] => []
  | x :: xs =>
    (xs.filterMap fun y =>
      if h : x.val < y.val then some (Edge9.mk x y h)
      else if h' : y.val < x.val then some (Edge9.mk y x h')
      else none) ++ pairsOfVerts xs

private theorem pairsOfVerts_length (L : List (Fin 9)) (hnd : L.Nodup) :
    2 * (pairsOfVerts L).length = L.length * (L.length - 1) := by
  induction L with
  | nil => simp [pairsOfVerts]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [pairsOfVerts, List.length_append, List.length_cons]
    have hfm : (xs.filterMap fun y =>
        if h : x.val < y.val then some (Edge9.mk x y h)
        else if h' : y.val < x.val then some (Edge9.mk y x h')
        else none).length = xs.length := by
      clear ih
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.nodup_cons] at hnd
        simp only [List.filterMap_cons, List.length_cons]
        have hxy : x ≠ y := fun h => hnd.1 (by simp [h])
        have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        have ihy' := ihy ⟨fun h => hnd.1 (by simp [h]), hnd.2.2⟩
        by_cases h1 : x.val < y.val
        · simp [h1, ihy']
        · have h2 : y.val < x.val := by omega
          simp [h1, h2, ihy']
    have ih' := ih hnd.2
    rw [hfm]
    cases xs with
    | nil => exact ih'
    | cons y ys =>
      simp only [List.length_cons] at ih' ⊢
      have hmul : (ys.length + 1 + 1) * (ys.length + 1 + 1 - 1) =
          (ys.length + 1) * (ys.length + 1 - 1) + 2 * (ys.length + 1) := by
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.mul_add]
        omega
      omega

private theorem pairsOfVerts_mem (L : List (Fin 9)) (hnd : L.Nodup) :
    ∀ e ∈ pairsOfVerts L, e.a ∈ L ∧ e.b ∈ L := by
  induction L with
  | nil => simp [pairsOfVerts]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    intro e he
    simp only [pairsOfVerts, List.mem_append, List.mem_filterMap] at he
    rcases he with ⟨y, hy, hsome⟩ | he_xs
    · by_cases h1 : x.val < y.val
      · simp [h1] at hsome; subst hsome; simp [hy]
      · by_cases h2 : y.val < x.val
        · simp [h1, h2] at hsome; subst hsome; simp [hy]
        · simp [h1, h2] at hsome
    · obtain ⟨ha, hb⟩ := ih hnd.2 e he_xs
      exact ⟨by simp [ha], by simp [hb]⟩

private theorem pairsOfVerts_nodup (L : List (Fin 9)) (hnd : L.Nodup) :
    (pairsOfVerts L).Nodup := by
  induction L with
  | nil => simp [pairsOfVerts]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [pairsOfVerts, List.nodup_append]
    refine ⟨?_, ih hnd.2, ?_⟩
    · -- filterMap is Nodup because xs is Nodup and y ↦ edge(x,y) is injective
      clear ih
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.nodup_cons] at hnd
        simp only [List.filterMap_cons]
        have hxy : x ≠ y := fun h => hnd.1 (by simp [h])
        have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        have ihy' := ihy ⟨fun h => hnd.1 (by simp [h]), hnd.2.2⟩
        by_cases h1 : x.val < y.val
        · simp only [h1, ↓reduceDIte, List.nodup_cons]
          refine ⟨?_, ihy'⟩
          intro hmem
          simp only [List.mem_filterMap] at hmem
          obtain ⟨z, hz, hsz⟩ := hmem
          by_cases h1z : x.val < z.val
          · simp [h1z] at hsz; subst hsz; exact hnd.2.1 hz
          · by_cases h2z : z.val < x.val
            · simp [h1z, h2z] at hsz; rcases hsz with ⟨rfl, rfl⟩; omega
            · simp [h1z, h2z] at hsz
        · have h2 : y.val < x.val := by omega
          simp only [h1, ↓reduceDIte, h2, List.nodup_cons]
          refine ⟨?_, ihy'⟩
          intro hmem
          simp only [List.mem_filterMap] at hmem
          obtain ⟨z, hz, hsz⟩ := hmem
          by_cases h1z : x.val < z.val
          · simp [h1z] at hsz; rcases hsz with ⟨rfl, rfl⟩; omega
          · by_cases h2z : z.val < x.val
            · simp [h1z, h2z] at hsz; subst hsz; exact hnd.2.1 hz
            · simp [h1z, h2z] at hsz
    · intro e he1 b he2 heq
      subst heq
      have ⟨ha, hb⟩ := pairsOfVerts_mem xs hnd.2 e he2
      simp only [List.mem_filterMap] at he1
      obtain ⟨y, hy, hsy⟩ := he1
      by_cases h1 : x.val < y.val
      · simp [h1] at hsy; subst hsy; exact hnd.1 ha
      · by_cases h2 : y.val < x.val
        · simp [h1, h2] at hsy; subst hsy; exact hnd.1 hb
        · simp [h1, h2] at hsy

private theorem filter_add_filter_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem sum_le_3_mul {α : Type} (L : List α) (g : α → Nat) (hg : ∀ x ∈ L, g x ≤ 3) :
    (L.map g).sum ≤ 3 * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hg a (by simp)
    have ht := ih (fun x hx => hg x (by simp [hx]))
    omega

/-- Every vertex clique cover of L(K_9) uses at least 7 cliques, refuting 08b5d6b0 (7 > 3*2). -/
theorem refutes_08b5d6b0 (k : Nat) (cover : Edge9 → Fin k)
    (hcover : ∀ e1 e2 : Edge9, cover e1 = cover e2 → e1 = e2 ∨ adj e1 e2 = true) :
    k ≥ 7 := by
  rcases Nat.lt_or_ge k 7 with hk | hk
  · exfalso
    -- Lift cover to Fin 6 via Fin.castLE
    let cov6 : Edge9 → Fin 6 := fun e => ⟨(cover e).val, by omega⟩
    have hcov6 : ∀ e1 e2 : Edge9, cov6 e1 = cov6 e2 → e1 = e2 ∨ adj e1 e2 = true := by
      intro e1 e2 heq
      apply hcover
      exact Fin.ext (by simpa [cov6] using congrArg Fin.val heq)
    let starVertOf (c : Fin 6) : Option (Fin 9) :=
      (List.finRange 9).find? (fun v => allEdges9.all (fun e => cov6 e != c || hasVertex e v))
    let starColors : List (Fin 6) :=
      (List.finRange 6).filter (fun c => (starVertOf c).isSome)
    let nonStarColors : List (Fin 6) :=
      (List.finRange 6).filter (fun c => (starVertOf c).isNone)
    let starVerts : List (Fin 9) :=
      starColors.filterMap starVertOf
    let uncovVerts : List (Fin 9) :=
      (List.finRange 9).filter (fun v => v ∉ starVerts)
    let uncovEdges : List Edge9 :=
      allEdges9.filter (fun e => e.a ∈ uncovVerts && e.b ∈ uncovVerts)
    -- Every edge in uncovEdges has a nonStarColor
    have huncov_col : ∀ e ∈ uncovEdges, cov6 e ∈ nonStarColors := by
      intro e he
      simp only [uncovEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he
      simp only [nonStarColors, List.mem_filter, List.mem_finRange, true_and]
      cases hst : starVertOf (cov6 e) with
      | none => rfl
      | some v =>
        exfalso
        have hv_prop := List.find?_some hst
        simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hv_prop
        have he_has : hasVertex e v = true := by
          rcases hv_prop e (mem_allEdges9 e) with hne | hh
          · exact absurd rfl hne
          · exact hh
        have hv_in_sv : v ∈ starVerts := by
          simp only [starVerts, List.mem_filterMap, starColors, List.mem_filter,
            List.mem_finRange, true_and]
          exact ⟨cov6 e, by simp [hst], hst⟩
        simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at he_has
        have ha_uncov : e.a ∉ starVerts := by
          have := he.2.1
          simp only [uncovVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
          exact this
        have hb_uncov : e.b ∉ starVerts := by
          have := he.2.2
          simp only [uncovVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at this
          exact this
        rcases he_has with rfl | rfl
        · exact ha_uncov hv_in_sv
        · exact hb_uncov hv_in_sv
    -- Each non-star color covers at most 3 edges of uncovEdges
    have hnonstar_le3 : ∀ c ∈ nonStarColors,
        (uncovEdges.filter (fun e => cov6 e == c)).length ≤ 3 := by
      intro c hc
      let L := allEdges9.filter (fun e => cov6 e == c)
      have hsub_L : (uncovEdges.filter (fun e => cov6 e == c)).length ≤ L.length := by
        apply List.Sublist.length_le
        -- uncovEdges is a sublist of allEdges9, so filtering preserves sublist
        exact (List.filter_sublist).filter _
      have hL_le3 : L.length ≤ 3 := by
        apply non_star_clique_le_3 L
        · exact nodup_allEdges9.filter _
        · intro e1 he1 e2 he2
          simp only [L, List.mem_filter, beq_iff_eq] at he1 he2
          exact hcov6 e1 e2 (he1.2.trans he2.2.symm)
        · intro v
          simp only [nonStarColors, List.mem_filter, List.mem_finRange, true_and] at hc
          have hnone : starVertOf c = none := by
            cases h : starVertOf c
            · rfl
            · simp [h] at hc
          have hnot : (allEdges9.all (fun e => cov6 e != c || hasVertex e v)) = false := by
            cases hall : allEdges9.all (fun e => cov6 e != c || hasVertex e v)
            · rfl
            · exfalso
              have hsome : starVertOf c ≠ none := by
                intro hcon
                have hnone_v := List.find?_eq_none.mp hcon v (List.mem_finRange v)
                rw [hall] at hnone_v
                contradiction
              exact hsome hnone
          simp only [List.all_eq_false] at hnot
          obtain ⟨e, he_mem, hbad⟩ := hnot
          have hb1 : (cov6 e != c) = false := by cases h1 : cov6 e != c <;> simp_all
          have hb2 : hasVertex e v = false := by cases h2 : hasVertex e v <;> simp_all
          have hcov_eq : (cov6 e == c) = true := by
            cases hce : cov6 e == c
            · simp [bne, hce] at hb1
            · rfl
          refine ⟨e, ?_, hb2⟩
          dsimp only [L]
          rw [List.mem_filter]
          exact ⟨he_mem, hcov_eq⟩
      omega
    -- Bound on uncovEdges.length from above
    have hupper : uncovEdges.length ≤ 3 * nonStarColors.length := by
      have hsum := sum_filter_le uncovEdges nonStarColors cov6 huncov_col
      have hmap_le := sum_le_3_mul nonStarColors (fun c => (uncovEdges.filter (fun e => cov6 e == c)).length) hnonstar_le3
      omega
    -- Lower bound on uncovEdges.length from uncovVerts.length
    have h_sv_len : starVerts.length ≤ starColors.length := by
      simp only [starVerts]
      exact List.length_filterMap_le _ _
    have h_sc_nsc : starColors.length + nonStarColors.length = 6 := by
      have hpart := filter_add_filter_not (List.finRange 6) (fun c => (starVertOf c).isSome)
      simp only [List.length_finRange] at hpart
      have hnsc_eq : nonStarColors = (List.finRange 6).filter (fun c => !(starVertOf c).isSome) := by
        simp only [nonStarColors]
        congr 1; ext c; cases starVertOf c <;> rfl
      change starColors.length + ((List.finRange 6).filter (fun c => !(starVertOf c).isSome)).length = 6 at hpart
      rw [← hnsc_eq] at hpart
      exact hpart
    -- uncovVerts.length >= 9 - starVerts.length
    have h_uv_len : 9 ≤ uncovVerts.length + starVerts.length := by
      have hpart := filter_add_filter_not (List.finRange 9) (fun v => decide (v ∉ starVerts))
      simp only [List.length_finRange] at hpart
      change uncovVerts.length + ((List.finRange 9).filter (fun v => !decide (v ∉ starVerts))).length = 9 at hpart
      have hcomp_le : ((List.finRange 9).filter (fun v => !decide (v ∉ starVerts))).length ≤ starVerts.length := by
        apply nodup_subset_length_le
        · exact (List.nodup_finRange 9).filter _
        · intro v hv
          simp only [List.mem_filter, List.mem_finRange, true_and] at hv
          by_cases hvs : v ∈ starVerts
          · exact hvs
          · simp [hvs] at hv
      omega
    -- Lower bound: uncovVerts.length * (uncovVerts.length - 1) <= 2 * uncovEdges.length
    have h_uv_nodup : uncovVerts.Nodup := (List.nodup_finRange 9).filter _
    have h_pairs_sub : (pairsOfVerts uncovVerts).length ≤ uncovEdges.length := by
      apply nodup_subset_length_le
      · exact pairsOfVerts_nodup uncovVerts h_uv_nodup
      · intro e he
        have ⟨ha, hb⟩ := pairsOfVerts_mem uncovVerts h_uv_nodup e he
        simp only [uncovEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨mem_allEdges9 e, ha, hb⟩
    have h_pairs_len := pairsOfVerts_length uncovVerts h_uv_nodup
    -- Combine: u*(u-1) <= 6*nonStarColors.length with u >= 9 - s, s + nonStarColors.length = 6
    have hs6 : starVerts.length ≤ 6 := by
      have h1 : starColors.length ≤ 6 := by omega
      omega
    have h_quad : uncovVerts.length * (uncovVerts.length - 1) ≤ 6 * nonStarColors.length := by omega
    have h_u_ge : 9 - starVerts.length ≤ uncovVerts.length := by omega
    have h_u_mono : (9 - starVerts.length) * (8 - starVerts.length) ≤
        uncovVerts.length * (uncovVerts.length - 1) := by
      exact Nat.mul_le_mul h_u_ge (by omega)
    have h_final : (9 - starVerts.length) * (8 - starVerts.length) ≤ 6 * (6 - starVerts.length) := by
      omega
    -- Contradiction for every starVerts.length ∈ {0..6}
    rcases Nat.eq_or_lt_of_le hs6 with h6 | h5
    · rw [h6] at h_final; omega
    · rcases Nat.eq_or_lt_of_le (by omega : starVerts.length ≤ 5) with h5' | h4
      · rw [h5'] at h_final; omega
      · rcases Nat.eq_or_lt_of_le (by omega : starVerts.length ≤ 4) with h4' | h3
        · rw [h4'] at h_final; omega
        · rcases Nat.eq_or_lt_of_le (by omega : starVerts.length ≤ 3) with h3' | h2
          · rw [h3'] at h_final; omega
          · rcases Nat.eq_or_lt_of_le (by omega : starVerts.length ≤ 2) with h2' | h1
            · rw [h2'] at h_final; omega
            · rcases Nat.eq_or_lt_of_le (by omega : starVerts.length ≤ 1) with h1' | h0
              · rw [h1'] at h_final; omega
              · have h0' : starVerts.length = 0 := by omega
                rw [h0'] at h_final; omega
  · exact hk

end GraffitiLean.AGF_LineK9
