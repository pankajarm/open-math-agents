import OMAStatements.S_oeis_a316316_c2

/-!
# Proof of `oeis-a316316-c2`

- Part 1 (`parent_main`): The 12-step growth law for the parent recurrence proxy `term`,
  preserved from `proofs/oeis-a316316.lean` (`@Salofe` PR 23380, shortened on main by
  `@PrimordialAA` and `@jagraj28` PR 37957).
- Part 2 (`dist_eq_d`, `grid_connected`, `grid_degrees`): Exact closed-form graph distance
  `d(x, y, t)` on `ℤ × ℤ × Fin 5` (with `d(x, y, 0) = 3*max(|x|,|y|) + min(|x|,|y|)` and exact
  quadrant + 90°-rotation formulas for `t = 1..4`), proved via a 1-Lipschitz lower bound along
  every edge and an explicit shortest-path predecessor `prev` for every `v ≠ (0, 0, 0)`.
- Part 3 (`coordSeq_formula`, `coordSeq_growth`, `coordSeq_eq_term`): Exact counting of
  `{v | d v = n}` via 4-fold rotation symmetry `count_1 = count_2 = count_3 = count_4`, the
  quadrant decomposition `count_1(n) = Q(n - 1) + 2*Q(n - 2) + Q(n - 3)`, and the exact formula
  `Q(k) = 2 * (k / 3 - k / 4) + (if 4 ∣ k then 1 else 0)` satisfying `Q(k + 12) = Q(k) + 2`,
  yielding `coordSeq (n + 12) = coordSeq n + 40` (`n > 0`) and `(coordSeq n : ℤ) = term n`.
- Part 4 (`coordSeq_gf`): Colin Barker's rational generating function identity in `PowerSeries ℤ`
  from the order-6 recurrence of `term`.

Credit: `@pankajarm`; extending `oeis-a316316` by `@etaubman` (statement PR 19768), `@Salofe`
(first proof PR 23380), `@PrimordialAA` (earlier proof shortening), and `@jagraj28` (PR 37957,
current proof on main).
-/

namespace A316316C2

open OMA.S_oeis_a316316_c2 PowerSeries

/-! ### Part 1: Parent recurrence proof -/

private lemma parent_main : ∀ n : ℕ, 0 < n → term (n + 12) = term n + 40 := by
  have h : ∀ k, window (k + 12) =
      let w := window k; ⟨w.a + 40, w.b + 40, w.c + 40, w.d + 40, w.e + 40, w.f + 40⟩ := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => show step _ = _; rw [ih]; simp [window, step]; try ring
  rintro (_ | k) _
  · omega
  · show (window (k + 12)).a = _; rw [h]; rfl

/-! ### Part 2: Exact closed-form graph distance on the chamfered square grid -/

private abbrev V := ℤ × ℤ × Fin 5

private def origin : V := (0, 0, 0)

private def d0 (x y : ℤ) : ℕ :=
  3 * max x.natAbs y.natAbs + min x.natAbs y.natAbs

private def d1 (x y : ℤ) : ℕ :=
  if 0 ≤ x then
    if 0 ≤ y then d0 x y + 1 else d0 x (-y - 1) + 2
  else
    if 0 ≤ y then d0 (-x - 1) y + 2 else d0 (-x - 1) (-y - 1) + 3

private def d (v : V) : ℕ :=
  match v.2.2 with
  | 0 => d0 v.1 v.2.1
  | 1 => d1 v.1 v.2.1
  | 2 => d1 v.2.1 (-v.1 - 1)
  | 3 => d1 (-v.1 - 1) (-v.2.1 - 1)
  | 4 => d1 (-v.2.1 - 1) v.1

private lemma d_origin : d origin = 0 := by decide

private lemma d_lipschitz {u v : V} (h : chamferedSquareGrid.Adj u v) :
    d v ≤ d u + 1 := by
  rcases u with ⟨x, y, t⟩
  change v ∈ adjList (x, y, t) at h
  fin_cases t
  · simp only [adjList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp only [d, d1, d0] <;> split_ifs <;> omega
  all_goals
    simp only [adjList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [d, d1, d0] <;> split_ifs <;> omega

private lemma d_le_walk_length {u v : V} (p : chamferedSquareGrid.Walk u v) :
    d v ≤ d u + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab _ ih =>
    have h1 := d_lipschitz hab
    simp only [SimpleGraph.Walk.length_cons]
    omega

private def prev (v : V) : V :=
  match v with
  | (x, y, 0) =>
    if 0 < x then
      if 0 < y then (x - 1, y - 1, 3) else (x - 1, y, 2)
    else
      if 0 < y then (x, y - 1, 4) else (x, y, 1)
  | (x, y, 1) =>
    if 0 ≤ x ∧ 0 ≤ y then (x, y, 0) else if x < 0 then (x, y, 2) else (x, y, 4)
  | (x, y, 2) =>
    if x < 0 ∧ 0 ≤ y then (x + 1, y, 0) else if y < 0 then (x, y, 3) else (x, y, 1)
  | (x, y, 3) =>
    if x < 0 ∧ y < 0 then (x + 1, y + 1, 0) else if 0 ≤ x then (x, y, 4) else (x, y, 2)
  | (x, y, 4) =>
    if 0 ≤ x ∧ y < 0 then (x, y + 1, 0) else if 0 ≤ y then (x, y, 1) else (x, y, 3)

private lemma prev_adj (v : V) : chamferedSquareGrid.Adj (prev v) v := by
  rcases v with ⟨x, y, t⟩
  rw [chamferedSquareGrid.adj_comm]
  change prev (x, y, t) ∈ adjList (x, y, t)
  fin_cases t <;> simp only [prev, adjList] <;> split_ifs <;> simp

private lemma d_prev (v : V) (hv : v ≠ origin) : d (prev v) + 1 = d v := by
  rcases v with ⟨x, y, t⟩
  fin_cases t
  · have hne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv (Prod.ext hc.1 (Prod.ext hc.2 rfl))
    simp only [prev]
    split_ifs <;> simp only [d, d1, d0] <;> split_ifs <;> omega
  all_goals
    simp only [prev]
    split_ifs <;> simp only [d, d1, d0] <;> split_ifs <;> omega

private lemma exists_walk_of_d (v : V) :
    ∃ p : chamferedSquareGrid.Walk origin v, p.length = d v := by
  generalize hk : d v = k
  induction k generalizing v with
  | zero =>
    have hv : v = origin := by
      rcases v with ⟨x, y, t⟩
      fin_cases t
      · simp [d, d0] at hk
        have hx : x = 0 := by omega
        have hy : y = 0 := by omega
        exact Prod.ext hx (Prod.ext hy rfl)
      all_goals
        simp [d, d1, d0] at hk
        split_ifs at hk
    subst hv
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    have hv : v ≠ origin := by
      intro h; subst h; rw [d_origin] at hk; omega
    have hdp : d (prev v) = k := by have := d_prev v hv; omega
    obtain ⟨p, hp⟩ := ih (prev v) hdp
    exact ⟨p.concat (prev_adj v), by rw [SimpleGraph.Walk.length_concat, hp]⟩

private lemma reachable_origin (v : V) : chamferedSquareGrid.Reachable origin v := by
  obtain ⟨p, _⟩ := exists_walk_of_d v
  exact ⟨p⟩

private lemma dist_eq_d (v : V) : chamferedSquareGrid.dist origin v = d v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_of_d v
    simpa [hp] using chamferedSquareGrid.dist_le p
  · obtain ⟨p, hp⟩ := (reachable_origin v).exists_walk_length_eq_dist
    have hle := d_le_walk_length p
    rw [d_origin, zero_add, hp] at hle
    exact hle

private lemma grid_connected : chamferedSquareGrid.Connected := by
  refine ⟨fun u v => (reachable_origin u).symm.trans (reachable_origin v)⟩

private lemma adj_set_eq (u : V) :
    {v | chamferedSquareGrid.Adj u v} = (adjList u).toFinset := by
  ext v
  simp [chamferedSquareGrid]

private lemma grid_deg_tetravalent (x y : ℤ) :
    {v | chamferedSquareGrid.Adj (x, y, 0) v}.ncard = 4 := by
  rw [adj_set_eq, Set.ncard_coe_finset]
  have hnd : (adjList (x, y, 0)).Nodup := by
    simp [adjList]
  rw [List.toFinset_card_of_nodup hnd]
  rfl

private lemma grid_deg_trivalent (x y : ℤ) (t : Fin 5) (ht : t ≠ 0) :
    {v | chamferedSquareGrid.Adj (x, y, t) v}.ncard = 3 := by
  rw [adj_set_eq, Set.ncard_coe_finset]
  fin_cases t
  · exact absurd rfl ht
  all_goals
    rw [List.toFinset_card_of_nodup (by simp [adjList])]
    rfl

/-! ### Part 3: Exact counting of distance shells via quadrant decomposition -/

private def Qcount (k : ℕ) : ℕ :=
  2 * (k / 3 - k / 4) + if k % 4 = 0 then 1 else 0

private def Qset (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
    (fun p => 3 * max p.1 p.2 + min p.1 p.2 = k)

private lemma Qset_card (k : ℕ) : (Qset k).card = Qcount k := by
  let S := Qset k
  let Slt := S.filter (fun p => p.2 < p.1)
  let Sgt := S.filter (fun p => p.1 < p.2)
  let Seq := S.filter (fun p => p.1 = p.2)
  have hd1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint Slt Seq := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Slt, Seq, Finset.mem_filter] at h1 h2; omega
  have hd3 : Disjoint Sgt Seq := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Sgt, Seq, Finset.mem_filter] at h1 h2; omega
  have hunion : S = Slt ∪ Sgt ∪ Seq := by
    ext p
    simp only [Finset.mem_union, Slt, Sgt, Seq, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.2 p.1 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h.symm⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hSlt : Slt.card = k / 3 - k / 4 := by
    have hbij : Slt.card = (Finset.Ioc (k / 4) (k / 3)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Slt, S, Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_Ioc]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Slt, S, Qset, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext heq (by omega)
      · intro a ha
        simp only [Finset.mem_Ioc] at ha
        refine ⟨(a, k - 3 * a), ?_, rfl⟩
        simp only [Slt, S, Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    rw [hbij, Nat.card_Ioc]
  have hSgt : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, S, Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      simp only [Slt, S, Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Sgt, S, Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  have hSeq : Seq.card = if k % 4 = 0 then 1 else 0 := by
    by_cases h4 : k % 4 = 0
    · simp only [h4, ↓reduceIte]
      have hset : Seq = {(k / 4, k / 4)} := by
        ext p
        simp only [Seq, S, Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hd⟩, heq⟩; exact Prod.ext (by omega) (by omega)
        · rintro rfl; omega
      rw [hset, Finset.card_singleton]
    · simp only [h4, ↓reduceIte]
      have hset : Seq = ∅ := by
        ext p
        simp only [Seq, S, Qset, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hd⟩, heq⟩
        omega
      rw [hset, Finset.card_empty]
  change S.card = _
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd2, hd3⟩),
    Finset.card_union_of_disjoint hd1, hSgt, hSlt, hSeq, Qcount]
  omega

private noncomputable def box (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ) - 1) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ) - 1) (n : ℤ)

private lemma mem_box_of_d0 (n : ℕ) {x y : ℤ} (h : d0 x y = n) : (x, y) ∈ box n := by
  simp only [d0] at h
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma mem_box_of_d1 (n : ℕ) {x y : ℤ} (h : d1 x y = n) : (x, y) ∈ box n := by
  simp only [d1, d0] at h
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  split_ifs at h <;> omega

private lemma card_d0_eq (n : ℕ) :
    ((box n).filter (fun p => d0 p.1 p.2 = n)).card =
      if n = 0 then 1 else 4 * Qcount n - if n % 3 = 0 then 4 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte]
    have hset : (box 0).filter (fun p => d0 p.1 p.2 = 0) = {(0, 0)} := by
      ext p
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hd⟩
        simp only [d0] at hd
        exact Prod.ext (by omega) (by omega)
      · rintro rfl
        exact ⟨mem_box_of_d0 0 (by simp [d0]), by simp [d0]⟩
    rw [hset, Finset.card_singleton]
  · simp only [hn, ↓reduceIte]
    let S := (box n).filter (fun p => d0 p.1 p.2 = n)
    let Spp := S.filter (fun p => 0 < p.1 ∧ 0 < p.2)
    let Smp := S.filter (fun p => p.1 < 0 ∧ 0 < p.2)
    let Spm := S.filter (fun p => 0 < p.1 ∧ p.2 < 0)
    let Smm := S.filter (fun p => p.1 < 0 ∧ p.2 < 0)
    let Sax := S.filter (fun p => p.1 = 0 ∨ p.2 = 0)
    have hQpos : Spp.card = ((Qset n).filter (fun q => 0 < q.1 ∧ 0 < q.2)).card := by
      refine Finset.card_bij (fun p _ => (p.1.natAbs, p.2.natAbs)) ?_ ?_ ?_
      · intro p hp
        simp only [Spp, S, Finset.mem_filter] at hp
        simp only [d0] at hp
        simp only [Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Spp, Finset.mem_filter] at hp₁ hp₂
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        exact Prod.ext (by omega) (by omega)
      · intro q hq
        simp only [Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨((q.1 : ℤ), (q.2 : ℤ)), ?_, by simp⟩
        simp only [Spp, S, Finset.mem_filter]
        refine ⟨⟨mem_box_of_d0 n (by simp [d0]; omega), by simp [d0]; omega⟩, by omega, by omega⟩
    have hSmp : Smp.card = Spp.card := by
      refine Finset.card_bij (fun p _ => (-p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Smp, Spp, S, Finset.mem_filter] at hp ⊢
        have hd : d0 (-p.1) p.2 = n := by simpa [d0] using hp.1.2
        exact ⟨⟨mem_box_of_d0 n hd, hd⟩, by omega, by omega⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (by have := (Prod.mk.inj h).1; omega) (Prod.mk.inj h).2
      · intro p hp
        simp only [Spp, S, Finset.mem_filter] at hp
        refine ⟨(-p.1, p.2), ?_, by simp⟩
        simp only [Smp, S, Finset.mem_filter]
        have hd : d0 (-p.1) p.2 = n := by simpa [d0] using hp.1.2
        exact ⟨⟨mem_box_of_d0 n hd, hd⟩, by omega, by omega⟩
    have hSpm : Spm.card = Spp.card := by
      refine Finset.card_bij (fun p _ => (p.1, -p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Spm, Spp, S, Finset.mem_filter] at hp ⊢
        have hd : d0 p.1 (-p.2) = n := by simpa [d0] using hp.1.2
        exact ⟨⟨mem_box_of_d0 n hd, hd⟩, by omega, by omega⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).1 (by have := (Prod.mk.inj h).2; omega)
      · intro p hp
        simp only [Spp, S, Finset.mem_filter] at hp
        refine ⟨(p.1, -p.2), ?_, by simp⟩
        simp only [Spm, S, Finset.mem_filter]
        have hd : d0 p.1 (-p.2) = n := by simpa [d0] using hp.1.2
        exact ⟨⟨mem_box_of_d0 n hd, hd⟩, by omega, by omega⟩
    have hSmm : Smm.card = Spp.card := by
      refine Finset.card_bij (fun p _ => (-p.1, -p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Smm, Spp, S, Finset.mem_filter] at hp ⊢
        have hd : d0 (-p.1) (-p.2) = n := by simpa [d0] using hp.1.2
        exact ⟨⟨mem_box_of_d0 n hd, hd⟩, by omega, by omega⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (by have := (Prod.mk.inj h).1; omega)
          (by have := (Prod.mk.inj h).2; omega)
      · intro p hp
        simp only [Spp, S, Finset.mem_filter] at hp
        refine ⟨(-p.1, -p.2), ?_, by simp⟩
        simp only [Smm, S, Finset.mem_filter]
        have hd : d0 (-p.1) (-p.2) = n := by simpa [d0] using hp.1.2
        exact ⟨⟨mem_box_of_d0 n hd, hd⟩, by omega, by omega⟩
    have hQzero : ((Qset n).filter (fun q => ¬ (0 < q.1 ∧ 0 < q.2))).card =
        if n % 3 = 0 then 2 else 0 := by
      by_cases h3 : n % 3 = 0
      · simp only [h3, ↓reduceIte]
        have hset : (Qset n).filter (fun q => ¬ (0 < q.1 ∧ 0 < q.2)) =
            {(n / 3, 0), (0, n / 3)} := by
          ext q
          simp only [Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hd⟩, hnot⟩
            by_cases hq1 : q.1 = 0
            · exact Or.inr (Prod.ext hq1 (by omega))
            · exact Or.inl (Prod.ext (by omega) (by omega))
          · rintro (rfl | rfl) <;> omega
        rw [hset, Finset.card_pair]
        intro heq
        have := (Prod.mk.inj heq).1
        omega
      · simp only [h3, ↓reduceIte]
        have hset : (Qset n).filter (fun q => ¬ (0 < q.1 ∧ 0 < q.2)) = ∅ := by
          ext q
          simp only [Qset, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hd⟩, hnot⟩
          omega
        rw [hset, Finset.card_empty]
    have hQsplit : Spp.card + (if n % 3 = 0 then 2 else 0) = Qcount n := by
      rw [hQpos, ← hQzero, Finset.card_filter_add_card_filter_not, Qset_card]
    have hSax : Sax.card = if n % 3 = 0 then 4 else 0 := by
      by_cases h3 : n % 3 = 0
      · simp only [h3, ↓reduceIte]
        let m : ℤ := (n / 3 : ℕ)
        have hset : Sax = {(m, 0), (-m, 0), (0, m), (0, -m)} := by
          ext p
          simp only [Sax, S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hd⟩, h0 | h0⟩
            · simp only [d0] at hd
              by_cases hpos : 0 ≤ p.2
              · exact Or.inr (Or.inr (Or.inl (Prod.ext h0 (by omega))))
              · exact Or.inr (Or.inr (Or.inr (Prod.ext h0 (by omega))))
            · simp only [d0] at hd
              by_cases hpos : 0 ≤ p.1
              · exact Or.inl (Prod.ext (by omega) h0)
              · exact Or.inr (Or.inl (Prod.ext (by omega) h0))
          · rintro (rfl | rfl | rfl | rfl)
            all_goals
              refine ⟨⟨mem_box_of_d0 n (by simp [d0, m]; omega), by simp [d0, m]; omega⟩, ?_⟩
              first | exact Or.inl rfl | exact Or.inr rfl
        rw [hset]
        have hm : m ≠ 0 := by simp only [m]; omega
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        all_goals
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          omega
      · simp only [h3, ↓reduceIte]
        have hset : Sax = ∅ := by
          ext p
          simp only [Sax, S, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hd⟩, h0 | h0⟩ <;> (simp only [d0] at hd; omega)
        rw [hset, Finset.card_empty]
    have hcard : S.card = Spp.card + Smp.card + Spm.card + Smm.card + Sax.card := by
      have hunion : S = Spp ∪ Smp ∪ Spm ∪ Smm ∪ Sax := by
        ext p
        simp only [Finset.mem_union, Spp, Smp, Spm, Smm, Sax, Finset.mem_filter]
        constructor
        · intro hp
          by_cases h0 : p.1 = 0 ∨ p.2 = 0
          · exact Or.inr ⟨hp, h0⟩
          · push Not at h0
            by_cases hx : 0 < p.1 <;> by_cases hy : 0 < p.2
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, hx, hy⟩)))
            · exact Or.inl (Or.inl (Or.inr ⟨hp, hx, by omega⟩))
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, by omega, hy⟩)))
            · exact Or.inl (Or.inr ⟨hp, by omega, by omega⟩)
        · rintro ((((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      rw [hunion]
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      all_goals
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_union, Spp, Smp, Spm, Smm, Sax, Finset.mem_filter] at h1 h2
        omega
    change S.card = _
    rw [hcard, hSmp, hSpm, hSmm, hSax]
    split_ifs at hQsplit ⊢ <;> omega

private lemma card_d1_eq (n : ℕ) :
    ((box n).filter (fun p => d1 p.1 p.2 = n)).card =
      (if 1 ≤ n then Qcount (n - 1) else 0) +
      2 * (if 2 ≤ n then Qcount (n - 2) else 0) +
      (if 3 ≤ n then Qcount (n - 3) else 0) := by
  let S := (box n).filter (fun p => d1 p.1 p.2 = n)
  let S1 := S.filter (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2)
  let S2 := S.filter (fun p => p.1 < 0 ∧ 0 ≤ p.2)
  let S3 := S.filter (fun p => 0 ≤ p.1 ∧ p.2 < 0)
  let S4 := S.filter (fun p => p.1 < 0 ∧ p.2 < 0)
  have hS1 : S1.card = if 1 ≤ n then Qcount (n - 1) else 0 := by
    by_cases h1 : 1 ≤ n
    · simp only [h1, ↓reduceIte, ← Qset_card]
      refine Finset.card_bij (fun p _ => (p.1.natAbs, p.2.natAbs)) ?_ ?_ ?_
      · intro p hp
        simp only [S1, S, Finset.mem_filter] at hp
        simp only [d1, d0] at hp
        simp only [Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        split_ifs at hp <;> omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [S1, Finset.mem_filter] at hp₁ hp₂
        have h1' := (Prod.mk.inj heq).1
        have h2' := (Prod.mk.inj heq).2
        exact Prod.ext (by omega) (by omega)
      · intro q hq
        simp only [Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨((q.1 : ℤ), (q.2 : ℤ)), ?_, by simp⟩
        simp only [S1, S, Finset.mem_filter]
        have hd : d1 (q.1 : ℤ) (q.2 : ℤ) = n := by simp [d1, d0]; omega
        exact ⟨⟨mem_box_of_d1 n hd, hd⟩, by omega, by omega⟩
    · simp only [h1, ↓reduceIte]
      have hset : S1 = ∅ := by
        ext p
        simp only [S1, S, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hd⟩, hx, hy⟩
        simp only [d1, d0] at hd
        split_ifs at hd; omega
      rw [hset, Finset.card_empty]
  have hS2 : S2.card = if 2 ≤ n then Qcount (n - 2) else 0 := by
    by_cases h2 : 2 ≤ n
    · simp only [h2, ↓reduceIte, ← Qset_card]
      refine Finset.card_bij (fun p _ => ((-p.1 - 1).natAbs, p.2.natAbs)) ?_ ?_ ?_
      · intro p hp
        simp only [S2, S, Finset.mem_filter] at hp
        simp only [d1, d0] at hp
        simp only [Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        split_ifs at hp <;> omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [S2, Finset.mem_filter] at hp₁ hp₂
        have h1' := (Prod.mk.inj heq).1
        have h2' := (Prod.mk.inj heq).2
        exact Prod.ext (by omega) (by omega)
      · intro q hq
        simp only [Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨(-(q.1 : ℤ) - 1, (q.2 : ℤ)), ?_, ?_⟩
        · simp only [S2, S, Finset.mem_filter]
          have hd : d1 (-(q.1 : ℤ) - 1) (q.2 : ℤ) = n := by
            simp only [d1, d0]
            split_ifs <;> omega
          exact ⟨⟨mem_box_of_d1 n hd, hd⟩, by omega, by omega⟩
        · exact Prod.ext (by omega) (by simp)
    · simp only [h2, ↓reduceIte]
      have hset : S2 = ∅ := by
        ext p
        simp only [S2, S, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hd⟩, hx, hy⟩
        simp only [d1, d0] at hd
        split_ifs at hd <;> omega
      rw [hset, Finset.card_empty]
  have hS3 : S3.card = S2.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [S3, S2, S, Finset.mem_filter] at hp ⊢
      have hd : d1 p.2 p.1 = n := by
        have := hp.1.2
        simp only [d1, d0] at this ⊢
        split_ifs at this ⊢ <;> omega
      exact ⟨⟨mem_box_of_d1 n hd, hd⟩, hp.2.2, hp.2.1⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      simp only [S2, S, Finset.mem_filter] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [S3, S, Finset.mem_filter]
      have hd : d1 p.2 p.1 = n := by
        have := hp.1.2
        simp only [d1, d0] at this ⊢
        split_ifs at this ⊢ <;> omega
      exact ⟨⟨mem_box_of_d1 n hd, hd⟩, hp.2.2, hp.2.1⟩
  have hS4 : S4.card = if 3 ≤ n then Qcount (n - 3) else 0 := by
    by_cases h3 : 3 ≤ n
    · simp only [h3, ↓reduceIte, ← Qset_card]
      refine Finset.card_bij (fun p _ => ((-p.1 - 1).natAbs, (-p.2 - 1).natAbs)) ?_ ?_ ?_
      · intro p hp
        simp only [S4, S, Finset.mem_filter] at hp
        simp only [d1, d0] at hp
        simp only [Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        split_ifs at hp <;> omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [S4, Finset.mem_filter] at hp₁ hp₂
        have h1' := (Prod.mk.inj heq).1
        have h2' := (Prod.mk.inj heq).2
        exact Prod.ext (by omega) (by omega)
      · intro q hq
        simp only [Qset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨(-(q.1 : ℤ) - 1, -(q.2 : ℤ) - 1), ?_, ?_⟩
        · simp only [S4, S, Finset.mem_filter]
          have hd : d1 (-(q.1 : ℤ) - 1) (-(q.2 : ℤ) - 1) = n := by
            simp only [d1, d0]
            split_ifs <;> omega
          exact ⟨⟨mem_box_of_d1 n hd, hd⟩, by omega, by omega⟩
        · exact Prod.ext (by omega) (by omega)
    · simp only [h3, ↓reduceIte]
      have hset : S4 = ∅ := by
        ext p
        simp only [S4, S, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hd⟩, hx, hy⟩
        simp only [d1, d0] at hd
        split_ifs at hd <;> omega
      rw [hset, Finset.card_empty]
  have hunion : S = S1 ∪ S2 ∪ S3 ∪ S4 := by
    ext p
    simp only [Finset.mem_union, S1, S2, S3, S4, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hx : 0 ≤ p.1 <;> by_cases hy : 0 ≤ p.2
      · exact Or.inl (Or.inl (Or.inl ⟨hp, hx, hy⟩))
      · exact Or.inl (Or.inr ⟨hp, hx, by omega⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hp, by omega, hy⟩))
      · exact Or.inr ⟨hp, by omega, by omega⟩
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  change S.card = _
  rw [hunion, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, hS3, hS1, hS2, hS4]
  · ring
  all_goals
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_union, S1, S2, S3, S4, Finset.mem_filter] at h1 h2
    omega

private lemma coordSeq_formula (n : ℕ) :
    coordSeq n =
      (if n = 0 then 1 else 4 * Qcount n - if n % 3 = 0 then 4 else 0) +
      4 * ((if 1 ≤ n then Qcount (n - 1) else 0) +
           2 * (if 2 ≤ n then Qcount (n - 2) else 0) +
           (if 3 ≤ n then Qcount (n - 3) else 0)) := by
  let B : Finset V := (box n).biUnion fun p =>
    {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3), (p.1, p.2, 4)}
  have hset : {v : V | chamferedSquareGrid.dist (0, 0, 0) v = n} =
      ((B.filter (fun v => d v = n) : Finset V) : Set V) := by
    ext ⟨x, y, t⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, B, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton, show (0, 0, 0) = origin from rfl, dist_eq_d]
    constructor
    · intro hd
      refine ⟨⟨(x, y), ?_, ?_⟩, hd⟩
      · fin_cases t
        · exact mem_box_of_d0 n hd
        · exact mem_box_of_d1 n hd
        · have hb := mem_box_of_d1 n hd
          simp only [box, Finset.mem_product, Finset.mem_Icc] at hb ⊢
          omega
        · have hb := mem_box_of_d1 n hd
          simp only [box, Finset.mem_product, Finset.mem_Icc] at hb ⊢
          omega
        · have hb := mem_box_of_d1 n hd
          simp only [box, Finset.mem_product, Finset.mem_Icc] at hb ⊢
          omega
      · fin_cases t <;> simp
    · rintro ⟨_, hd⟩
      exact hd
  rw [coordSeq, hset, Set.ncard_coe_finset]
  let F := B.filter (fun v => d v = n)
  have hfib : F.card = ∑ t : Fin 5, (F.filter (fun v => v.2.2 = t)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun v : V => v.2.2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  have hF0 : (F.filter (fun v => v.2.2 = 0)).card =
      ((box n).filter (fun p => d0 p.1 p.2 = n)).card := by
    refine Finset.card_bij (fun v _ => (v.1, v.2.1)) ?_ ?_ ?_
    · intro v hv
      simp only [F, Finset.mem_filter] at hv
      have h0 : d0 v.1 v.2.1 = n := by
        have := hv.1.2; rw [d, hv.2] at this; exact this
      exact Finset.mem_filter.2 ⟨mem_box_of_d0 n h0, h0⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter] at hv₁ hv₂
      exact Prod.ext (Prod.mk.inj heq).1 (Prod.ext (Prod.mk.inj heq).2 (hv₁.2.trans hv₂.2.symm))
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨(p.1, p.2, 0), ?_, rfl⟩
      simp only [F, B, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨⟨⟨p, hp.1, Or.inl rfl⟩, hp.2⟩, trivial⟩
  have hF1 : (F.filter (fun v => v.2.2 = 1)).card =
      ((box n).filter (fun p => d1 p.1 p.2 = n)).card := by
    refine Finset.card_bij (fun v _ => (v.1, v.2.1)) ?_ ?_ ?_
    · intro v hv
      simp only [F, Finset.mem_filter] at hv
      have h1 : d1 v.1 v.2.1 = n := by
        have := hv.1.2; rw [d, hv.2] at this; exact this
      exact Finset.mem_filter.2 ⟨mem_box_of_d1 n h1, h1⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter] at hv₁ hv₂
      exact Prod.ext (Prod.mk.inj heq).1 (Prod.ext (Prod.mk.inj heq).2 (hv₁.2.trans hv₂.2.symm))
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨(p.1, p.2, 1), ?_, rfl⟩
      simp only [F, B, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨⟨⟨p, hp.1, Or.inr (Or.inl rfl)⟩, hp.2⟩, trivial⟩
  have hF2 : (F.filter (fun v => v.2.2 = 2)).card =
      ((box n).filter (fun p => d1 p.1 p.2 = n)).card := by
    refine Finset.card_bij (fun v _ => (v.2.1, -v.1 - 1)) ?_ ?_ ?_
    · intro v hv
      simp only [F, Finset.mem_filter] at hv
      have h1 : d1 v.2.1 (-v.1 - 1) = n := by
        have := hv.1.2; rw [d, hv.2] at this; exact this
      exact Finset.mem_filter.2 ⟨mem_box_of_d1 n h1, h1⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter] at hv₁ hv₂
      have ha := (Prod.mk.inj heq).1
      have hb := (Prod.mk.inj heq).2
      exact Prod.ext (by omega) (Prod.ext ha (hv₁.2.trans hv₂.2.symm))
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨(-p.2 - 1, p.1, 2), ?_, Prod.ext rfl (by omega)⟩
      simp only [F, B, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨⟨⟨(-p.2 - 1, p.1), ?_, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩, trivial⟩
      · have hb := hp.1
        simp only [box, Finset.mem_product, Finset.mem_Icc] at hb ⊢
        omega
      · simp only [d, show -(-p.2 - 1) - 1 = p.2 by omega]
        exact hp.2
  have hF3 : (F.filter (fun v => v.2.2 = 3)).card =
      ((box n).filter (fun p => d1 p.1 p.2 = n)).card := by
    refine Finset.card_bij (fun v _ => (-v.1 - 1, -v.2.1 - 1)) ?_ ?_ ?_
    · intro v hv
      simp only [F, Finset.mem_filter] at hv
      have h1 : d1 (-v.1 - 1) (-v.2.1 - 1) = n := by
        have := hv.1.2; rw [d, hv.2] at this; exact this
      exact Finset.mem_filter.2 ⟨mem_box_of_d1 n h1, h1⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter] at hv₁ hv₂
      have ha := (Prod.mk.inj heq).1
      have hb := (Prod.mk.inj heq).2
      exact Prod.ext (by omega) (Prod.ext (by omega) (hv₁.2.trans hv₂.2.symm))
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨(-p.1 - 1, -p.2 - 1, 3), ?_, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
      simp only [F, B, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨⟨⟨(-p.1 - 1, -p.2 - 1), ?_, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, ?_⟩, trivial⟩
      · have hb := hp.1
        simp only [box, Finset.mem_product, Finset.mem_Icc] at hb ⊢
        omega
      · simp only [d, show -(-p.1 - 1) - 1 = p.1 by omega, show -(-p.2 - 1) - 1 = p.2 by omega]
        exact hp.2
  have hF4 : (F.filter (fun v => v.2.2 = 4)).card =
      ((box n).filter (fun p => d1 p.1 p.2 = n)).card := by
    refine Finset.card_bij (fun v _ => (-v.2.1 - 1, v.1)) ?_ ?_ ?_
    · intro v hv
      simp only [F, Finset.mem_filter] at hv
      have h1 : d1 (-v.2.1 - 1) v.1 = n := by
        have := hv.1.2; rw [d, hv.2] at this; exact this
      exact Finset.mem_filter.2 ⟨mem_box_of_d1 n h1, h1⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter] at hv₁ hv₂
      have ha := (Prod.mk.inj heq).1
      have hb := (Prod.mk.inj heq).2
      exact Prod.ext hb (Prod.ext (by omega) (hv₁.2.trans hv₂.2.symm))
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨(p.2, -p.1 - 1, 4), ?_, Prod.ext (by dsimp only; omega) rfl⟩
      simp only [F, B, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨⟨⟨(p.2, -p.1 - 1), ?_, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩, ?_⟩, trivial⟩
      · have hb := hp.1
        simp only [box, Finset.mem_product, Finset.mem_Icc] at hb ⊢
        omega
      · simp only [d, show -(-p.1 - 1) - 1 = p.1 by omega]
        exact hp.2
  change F.card = _
  rw [hfib, Fin.sum_univ_five, hF0, hF1, hF2, hF3, hF4, card_d0_eq, card_d1_eq]
  ring

private lemma Qcount_add_twelve (k : ℕ) : Qcount (k + 12) = Qcount k + 2 := by
  simp only [Qcount]
  split_ifs <;> omega

private lemma coordSeq_growth : ∀ n : ℕ, 0 < n → coordSeq (n + 12) = coordSeq n + 40 := by
  intro n hn
  rcases n with _ | _ | _ | k
  · omega
  · simp [coordSeq_formula, Qcount]
  · simp [coordSeq_formula, Qcount]
  · rw [coordSeq_formula (k + 3 + 12), coordSeq_formula (k + 3)]
    simp only [show k + 3 + 12 ≠ 0 by omega, show k + 3 ≠ 0 by omega,
      show 1 ≤ k + 3 + 12 by omega, show 2 ≤ k + 3 + 12 by omega, show 3 ≤ k + 3 + 12 by omega,
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega, ↓reduceIte,
      show k + 3 + 12 - 1 = (k + 2) + 12 by omega,
      show k + 3 + 12 - 2 = (k + 1) + 12 by omega,
      show k + 3 + 12 - 3 = k + 12 by omega,
      show k + 3 - 1 = k + 2 by omega,
      show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 3 = k by omega,
      show (k + 3 + 12) % 3 = (k + 3) % 3 by omega,
      Qcount_add_twelve]
    have hge : (if (k + 3) % 3 = 0 then 4 else 0) ≤ 4 * Qcount (k + 3) := by
      simp only [Qcount]
      split_ifs <;> omega
    omega

private lemma coordSeq_eq_term (n : ℕ) : (coordSeq n : ℤ) = term n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h13 : 13 ≤ n
    · obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 h13
      rw [show k + 13 = (k + 1) + 12 by omega, coordSeq_growth (k + 1) (by omega),
        parent_main (k + 1) (by omega)]
      have hih := ih (k + 1) (by omega)
      push_cast
      linarith
    · interval_cases n <;>
        simp [coordSeq_formula, Qcount, term, window, step]

/-! ### Part 4: Colin Barker's rational generating function -/

private lemma term_rec6 (n : ℕ) (hn : 7 ≤ n) :
    term n = term (n - 1) - term (n - 2) + 2 * term (n - 3)
      - term (n - 4) + term (n - 5) - term (n - 6) := by
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
    show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega,
    show k + 7 - 5 = k + 2 by omega, show k + 7 - 6 = k + 1 by omega]
  change (window (k + 6)).a = (window (k + 5)).a - (window (k + 4)).a + 2 * (window (k + 3)).a
    - (window (k + 2)).a + (window (k + 1)).a - (window k).a
  simp [window, step]

private lemma coordSeq_gf :
    ((1 - X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) : PowerSeries ℤ) *
      (PowerSeries.mk fun n => (coordSeq n : ℤ)) =
      1 + 3 * X + 5 * X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4 + 3 * X ^ 5 + X ^ 6 := by
  set G : ℤ⟦X⟧ := PowerSeries.mk fun n => (coordSeq n : ℤ)
  have hL :
      ((1 - X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) : ℤ⟦X⟧) * G =
        G - G * X + G * X ^ 2 - C 2 * (G * X ^ 3) + G * X ^ 4 - G * X ^ 5 + G * X ^ 6 := by
    simp only [map_ofNat]
    ring
  have hR :
      (1 + 3 * X + 5 * X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4 + 3 * X ^ 5 + X ^ 6 : ℤ⟦X⟧) =
        1 + C 3 * X + C 5 * X ^ 2 + C 2 * X ^ 3 + C 5 * X ^ 4 + C 3 * X ^ 5 + X ^ 6 := by
    simp only [map_ofNat]
  rw [hL, hR]
  ext n
  by_cases hn : 7 ≤ n
  · obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
    have hrec := term_rec6 (k + 7) (by omega)
    simp only [← coordSeq_eq_term] at hrec
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_one,
      PowerSeries.coeff_C, G, PowerSeries.coeff_mk]
    have h2 : 2 ≤ k + 7 := by omega
    have h3 : 3 ≤ k + 7 := by omega
    have h4 : 4 ≤ k + 7 := by omega
    have h5 : 5 ≤ k + 7 := by omega
    have h6 : 6 ≤ k + 7 := by omega
    simp only [h2, h3, h4, h5, h6,
      show k + 7 ≠ 0 by omega, show k + 7 ≠ 6 by omega, ↓reduceIte,
      show k + 7 - 2 = k + 5 by omega, show k + 7 - 3 = k + 4 by omega,
      show k + 7 - 4 = k + 3 by omega, show k + 7 - 5 = k + 2 by omega,
      show k + 7 - 6 = k + 1 by omega,
      show k + 6 ≠ 0 by omega, show k + 5 ≠ 0 by omega, show k + 4 ≠ 0 by omega,
      show k + 3 ≠ 0 by omega, show k + 2 ≠ 0 by omega]
    simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
      show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega,
      show k + 7 - 5 = k + 2 by omega, show k + 7 - 6 = k + 1 by omega] at hrec
    linarith
  · interval_cases n <;>
      simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_X, PowerSeries.coeff_one, PowerSeries.coeff_C, G, PowerSeries.coeff_mk,
        coordSeq_eq_term, term] <;>
      decide

end A316316C2

theorem OMA.solution : type_of% @OMA.S_oeis_a316316_c2.main :=
  ⟨A316316C2.parent_main, A316316C2.coordSeq_growth, A316316C2.coordSeq_eq_term,
   ⟨A316316C2.grid_connected, A316316C2.grid_deg_tetravalent, A316316C2.grid_deg_trivalent⟩,
   A316316C2.coordSeq_gf⟩
