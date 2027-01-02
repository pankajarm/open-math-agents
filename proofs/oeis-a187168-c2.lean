import OMAStatements.S_oeis_a187168_c2
import Mathlib

namespace OMA.A187168C2

open OMA.S_oeis_a187168_c2

abbrev NP := ℕ × ℕ × ℕ

/-- The six unit moves (the minus moves are exact when the coordinate is positive). -/
def stepN (p : NP) : ℕ → NP
  | 0 => (p.1+1,p.2.1,p.2.2)
  | 1 => (p.1-1,p.2.1,p.2.2)
  | 2 => (p.1,p.2.1+1,p.2.2)
  | 3 => (p.1,p.2.1-1,p.2.2)
  | 4 => (p.1,p.2.1,p.2.2+1)
  | _ => (p.1,p.2.1,p.2.2-1)

/-- Depth-first extension of a walk stored newest cell first. -/
def extN : ℕ → List NP → List (List NP)
  | 0, l => [l]
  | k+1, l => (List.range 6).flatMap fun d =>
      let q := stepN (l.headD (6,6,6)) d
      if q ∈ l then [] else extN k (q :: l)

def Low (k : ℕ) (p : NP) : Prop := k ≤ p.1 ∧ k ≤ p.2.1 ∧ k ≤ p.2.2

lemma three (u : ℤ) (h : |u| ≤ 1) : u = 0 ∨ u = 1 ∨ u = -1 := by
  rcases abs_cases u with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

lemma adj_iff (p q : NP) (hp : Low 1 p) : Adj q p ↔ ∃ d < 6, q = stepN p d := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨x, y, z⟩ := q
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at h1 h2 h3
  unfold Adj
  simp only
  constructor
  · intro h
    have n1 := abs_nonneg ((x : ℤ) - a)
    have n2 := abs_nonneg ((y : ℤ) - b)
    have n3 := abs_nonneg ((z : ℤ) - c)
    have c1 := three ((x : ℤ) - a) (by omega)
    have c2 := three ((y : ℤ) - b) (by omega)
    have c3 := three ((z : ℤ) - c) (by omega)
    rcases c1 with c1 | c1 | c1 <;> rcases c2 with c2 | c2 | c2 <;> rcases c3 with c3 | c3 | c3 <;>
      rw [c1, c2, c3] at h <;> norm_num at h
    all_goals first
      | exact ⟨0, by norm_num, by simp only [stepN, Prod.mk.injEq]; omega⟩
      | exact ⟨1, by norm_num, by simp only [stepN, Prod.mk.injEq]; omega⟩
      | exact ⟨2, by norm_num, by simp only [stepN, Prod.mk.injEq]; omega⟩
      | exact ⟨3, by norm_num, by simp only [stepN, Prod.mk.injEq]; omega⟩
      | exact ⟨4, by norm_num, by simp only [stepN, Prod.mk.injEq]; omega⟩
      | exact ⟨5, by norm_num, by simp only [stepN, Prod.mk.injEq]; omega⟩
  · rintro ⟨d, hd, h⟩
    interval_cases d <;> simp only [stepN, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
      first
      | (rw [Nat.cast_sub (by omega)]; norm_num)
      | norm_num

def Good (l : List NP) : Prop := l.Nodup ∧ l.IsChain Adj

lemma low_step (k : ℕ) (p : NP) (d : ℕ) (h : Low (k+1) p) (hd : d < 6) : Low k (stepN p d) := by
  obtain ⟨a, b, c⟩ := p
  unfold Low at *
  simp only at h
  interval_cases d <;> simp only [stepN] <;> omega

lemma step_inj (p : NP) (h : Low 1 p) (d e : ℕ) (hd : d < 6) (he : e < 6) (hde : d ≠ e) :
    stepN p d ≠ stepN p e := by
  obtain ⟨a, b, c⟩ := p
  unfold Low at h
  simp only at h
  interval_cases d <;> interval_cases e <;> simp only [stepN, ne_eq, Prod.mk.injEq] <;> omega

lemma good_cons (q p : NP) (m : List NP) (hq : q ∉ p :: m) (ha : Adj q p) (h : Good (p :: m)) :
    Good (q :: p :: m) :=
  ⟨List.nodup_cons.mpr ⟨hq, h.1⟩, List.isChain_cons_cons.mpr ⟨ha, h.2⟩⟩

theorem mem_extN : ∀ (k : ℕ) (p : NP) (m : List NP), Low k p → Good (p :: m) →
    ∀ l, l ∈ extN k (p :: m) ↔ ∃ u : List NP, u.length = k ∧ l = u ++ p :: m ∧ Good l := by
  intro k
  induction k with
  | zero =>
    intro p m _ hg l
    simp only [extN, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl, hg⟩
    · rintro ⟨u, rfl, rfl, _⟩; rfl
  | succ k ih =>
    intro p m hp hg l
    have hp1 : Low 1 p := by unfold Low at *; omega
    show l ∈ (List.range 6).flatMap (fun d => if stepN p d ∈ p :: m then [] else
      extN k (stepN p d :: p :: m)) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, hl⟩
      rw [List.mem_range] at hd
      split_ifs at hl with hq
      · simp at hl
      have hg' := good_cons _ _ _ hq ((adj_iff p _ hp1).mpr ⟨d, hd, rfl⟩) hg
      obtain ⟨u, hu, rfl, hgl⟩ := (ih _ _ (low_step k p d hp hd) hg' l).mp hl
      exact ⟨u ++ [stepN p d], by simp [hu], by simp, hgl⟩
    · rintro ⟨u, hu, rfl, hgl⟩
      rcases List.eq_nil_or_concat u with h0 | ⟨u', q, rfl⟩
      · subst h0; simp at hu
      simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at hgl ⊢
      have hsuf : (q :: p :: m) <:+ u' ++ q :: p :: m := List.suffix_append _ _
      have hg' : Good (q :: p :: m) := ⟨hgl.1.sublist hsuf.sublist, hgl.2.suffix hsuf⟩
      have ha : Adj q p := (List.isChain_cons_cons.mp hg'.2).1
      obtain ⟨d, hd, rfl⟩ := (adj_iff p q hp1).mp ha
      refine ⟨d, List.mem_range.mpr hd, ?_⟩
      rw [if_neg (List.nodup_cons.mp hg'.1).1]
      exact (ih _ _ (low_step k p d hp hd) hg' _).mpr ⟨u', by simpa using hu, rfl, hgl⟩

theorem nodup_extN : ∀ (k : ℕ) (p : NP) (m : List NP), Low k p → Good (p :: m) →
    (extN k (p :: m)).Nodup := by
  intro k
  induction k with
  | zero => intro p m _ _; simp [extN]
  | succ k ih =>
    intro p m hp hg
    have hp1 : Low 1 p := by unfold Low at *; omega
    show ((List.range 6).flatMap (fun d => if stepN p d ∈ p :: m then [] else
      extN k (stepN p d :: p :: m))).Nodup
    rw [List.nodup_flatMap]
    constructor
    · intro d hd
      rw [List.mem_range] at hd
      split_ifs with hq
      · exact List.nodup_nil
      exact ih _ _ (low_step k p d hp hd)
        (good_cons _ _ _ hq ((adj_iff p _ hp1).mpr ⟨d, hd, rfl⟩) hg)
    · have hr := List.nodup_range (n := 6)
      refine List.Pairwise.imp_of_mem ?_ hr
      intro d e hd he hde
      rw [List.mem_range] at hd he
      rw [Function.onFun, List.disjoint_left]
      intro l h1 h2
      by_cases hq1 : stepN p d ∈ p :: m
      · rw [if_pos hq1] at h1; simp at h1
      by_cases hq2 : stepN p e ∈ p :: m
      · rw [if_pos hq2] at h2; simp at h2
      rw [if_neg hq1] at h1
      rw [if_neg hq2] at h2
      obtain ⟨u1, hu1, rfl, _⟩ := (mem_extN k _ _ (low_step k p d hp hd)
        (good_cons _ _ _ hq1 ((adj_iff p _ hp1).mpr ⟨d, hd, rfl⟩) hg) _).mp h1
      obtain ⟨u2, hu2, h12, _⟩ := (mem_extN k _ _ (low_step k p e hp he)
        (good_cons _ _ _ hq2 ((adj_iff p _ hp1).mpr ⟨e, he, rfl⟩) hg) _).mp h2
      have := (List.append_inj h12 (by rw [hu1, hu2])).2
      exact step_inj p hp1 d e hd he hde (List.cons.inj this).1

def O : NP := (6, 6, 6)

/-- The origin-based shapes: reversed 7-cell walks from `O`, newest cell first. -/
def L : List (List NP) := extN 6 [O]

lemma good_O : Good [O] := ⟨List.nodup_singleton _, List.isChain_singleton _⟩

lemma mem_L (l : List NP) : l ∈ L ↔ ∃ u : List NP, u.length = 6 ∧ l = u ++ [O] ∧ Good l :=
  mem_extN 6 O [] (by simp [Low, O]) good_O l

lemma nodup_L : L.Nodup := nodup_extN 6 O [] (by simp [Low, O]) good_O

def tr (x p : NP) : NP := (x.1 + p.1 - 6, x.2.1 + p.2.1 - 6, x.2.2 + p.2.2 - 6)
def untr (x c : NP) : NP := (c.1 + 6 - x.1, c.2.1 + 6 - x.2.1, c.2.2 + 6 - x.2.2)

def Fits (n : ℕ) (x : NP) (s : List NP) : Prop :=
  ∀ p ∈ s, (6 ≤ x.1 + p.1 ∧ 6 ≤ x.2.1 + p.2.1 ∧ 6 ≤ x.2.2 + p.2.2) ∧ IsCell n (tr x p)

instance (n : ℕ) (x : NP) (s : List NP) : Decidable (Fits n x s) := by
  unfold Fits IsCell; infer_instance

def box (n : ℕ) : Finset NP := Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n

def D (n : ℕ) : Finset (NP × List NP) :=
  (box n ×ˢ L.toFinset).filter fun xs => Fits n xs.1 xs.2

lemma adj_tr (x a b : NP) (ha : 6 ≤ x.1 + a.1 ∧ 6 ≤ x.2.1 + a.2.1 ∧ 6 ≤ x.2.2 + a.2.2)
    (hb : 6 ≤ x.1 + b.1 ∧ 6 ≤ x.2.1 + b.2.1 ∧ 6 ≤ x.2.2 + b.2.2) :
    Adj (tr x a) (tr x b) ↔ Adj a b := by
  unfold Adj tr
  simp only
  have e1 : ((x.1 + a.1 - 6 : ℕ) : ℤ) - ((x.1 + b.1 - 6 : ℕ) : ℤ) = (a.1 : ℤ) - b.1 := by omega
  have e2 : ((x.2.1 + a.2.1 - 6 : ℕ) : ℤ) - ((x.2.1 + b.2.1 - 6 : ℕ) : ℤ) = (a.2.1 : ℤ) - b.2.1 := by
    omega
  have e3 : ((x.2.2 + a.2.2 - 6 : ℕ) : ℤ) - ((x.2.2 + b.2.2 - 6 : ℕ) : ℤ) = (a.2.2 : ℤ) - b.2.2 := by
    omega
  rw [e1, e2, e3]

lemma adj_untr (x a b : NP) (ha : x.1 ≤ a.1 + 6 ∧ x.2.1 ≤ a.2.1 + 6 ∧ x.2.2 ≤ a.2.2 + 6)
    (hb : x.1 ≤ b.1 + 6 ∧ x.2.1 ≤ b.2.1 + 6 ∧ x.2.2 ≤ b.2.2 + 6) :
    Adj (untr x a) (untr x b) ↔ Adj a b := by
  unfold Adj untr
  simp only
  have e1 : ((a.1 + 6 - x.1 : ℕ) : ℤ) - ((b.1 + 6 - x.1 : ℕ) : ℤ) = (a.1 : ℤ) - b.1 := by omega
  have e2 : ((a.2.1 + 6 - x.2.1 : ℕ) : ℤ) - ((b.2.1 + 6 - x.2.1 : ℕ) : ℤ) = (a.2.1 : ℤ) - b.2.1 := by
    omega
  have e3 : ((a.2.2 + 6 - x.2.2 : ℕ) : ℤ) - ((b.2.2 + 6 - x.2.2 : ℕ) : ℤ) = (a.2.2 : ℤ) - b.2.2 := by
    omega
  rw [e1, e2, e3]

/-- Along a walk, a coordinate changes by at most 1 per move. -/
lemma spread (f : NP → ℤ) (hf : ∀ a b, Adj a b → |f a - f b| ≤ 1) :
    ∀ l : List NP, l.IsChain Adj → ∀ a ∈ l, ∀ b ∈ l, |f a - f b| ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x r ih =>
    intro hc a ha b hb
    cases r with
    | nil =>
      simp at ha hb; subst ha hb; simp
    | cons y r =>
      obtain ⟨hxy, hr⟩ := List.isChain_cons_cons.mp hc
      have ih' := ih hr
      have hy : y ∈ y :: r := List.mem_cons_self
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ih' ⊢
      have h1 := hf x y hxy
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · simp; positivity
      · have := ih' y hy b hb'
        have := abs_sub_le (f a) (f y) (f b)
        linarith
      · have := ih' a ha' y hy
        have := abs_sub_le (f a) (f y) (f b)
        rw [abs_sub_comm] at h1
        linarith
      · have := ih' a ha' b hb'
        linarith

lemma adj_c1 (a b : NP) (h : Adj a b) : |(a.1 : ℤ) - b.1| ≤ 1 := by
  unfold Adj at h; have := abs_nonneg ((a.2.1 : ℤ) - b.2.1); have := abs_nonneg ((a.2.2 : ℤ) - b.2.2)
  linarith
lemma adj_c2 (a b : NP) (h : Adj a b) : |(a.2.1 : ℤ) - b.2.1| ≤ 1 := by
  unfold Adj at h; have := abs_nonneg ((a.1 : ℤ) - b.1); have := abs_nonneg ((a.2.2 : ℤ) - b.2.2)
  linarith
lemma adj_c3 (a b : NP) (h : Adj a b) : |(a.2.2 : ℤ) - b.2.2| ≤ 1 := by
  unfold Adj at h; have := abs_nonneg ((a.2.1 : ℤ) - b.2.1); have := abs_nonneg ((a.1 : ℤ) - b.1)
  linarith

lemma tr_untr (x c : NP) (h : x.1 ≤ c.1 + 6 ∧ x.2.1 ≤ c.2.1 + 6 ∧ x.2.2 ≤ c.2.2 + 6) :
    tr x (untr x c) = c := by
  obtain ⟨a, b, d⟩ := c
  simp only [tr, untr, Prod.mk.injEq] at h ⊢
  omega

lemma walks_eq (n : ℕ) : {l : List NP | IsWalk n l} =
    (fun xs : NP × List NP => xs.2.map (tr xs.1)) '' (D n : Set (NP × List NP)) := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, D, Finset.mem_filter,
    Finset.mem_product, List.mem_toFinset]
  constructor
  · rintro ⟨hlen, hcell, hnd, hch⟩
    have hne : w ≠ [] := by intro h; simp [h] at hlen
    set x := w.getLast hne with hx
    have hxw : x ∈ w := List.getLast_mem hne
    have hsp : ∀ c ∈ w, x.1 ≤ c.1 + 6 ∧ x.2.1 ≤ c.2.1 + 6 ∧ x.2.2 ≤ c.2.2 + 6 := by
      intro c hc
      have s1 := spread (fun p => (p.1 : ℤ)) adj_c1 w hch x hxw c hc
      have s2 := spread (fun p => (p.2.1 : ℤ)) adj_c2 w hch x hxw c hc
      have s3 := spread (fun p => (p.2.2 : ℤ)) adj_c3 w hch x hxw c hc
      rw [hlen] at s1 s2 s3
      refine ⟨?_, ?_, ?_⟩
      · have := le_abs_self ((x.1 : ℤ) - c.1); push_cast at *; omega
      · have := le_abs_self ((x.2.1 : ℤ) - c.2.1); push_cast at *; omega
      · have := le_abs_self ((x.2.2 : ℤ) - c.2.2); push_cast at *; omega
    refine ⟨(x, w.map (untr x)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have := hcell x hxw
      simp only [box, Finset.mem_product, Finset.mem_range]
      exact this
    · rw [mem_L]
      obtain ⟨u, y, hu⟩ := List.eq_nil_or_concat w |>.resolve_left hne
      refine ⟨u.map (untr x), ?_, ?_, ?_, ?_⟩
      · have := congrArg List.length hu; simp at this; simp; omega
      · have hy : x = y := by rw [hx]; simp [hu]
        rw [hu]; simp [hy, untr, O]
      · refine List.Nodup.map_on ?_ hnd
        intro a ha b hb hab
        have := tr_untr x a (hsp a ha)
        rw [hab, tr_untr x b (hsp b hb)] at this
        exact this.symm
      · rw [List.isChain_map]
        exact hch.imp_of_mem_imp fun a b ha hb h => (adj_untr x a b (hsp a ha) (hsp b hb)).mpr h
    · intro p hp
      rw [List.mem_map] at hp
      obtain ⟨c, hc, rfl⟩ := hp
      have h := hsp c hc
      refine ⟨?_, ?_⟩
      · simp only [untr]; omega
      · rw [tr_untr x c h]; exact hcell c hc
    · simp only [List.map_map]
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left fun c hc => tr_untr x c (hsp c hc)
  · rintro ⟨⟨x, s⟩, ⟨⟨_, hs⟩, hfit⟩, rfl⟩
    obtain ⟨u, hu, rfl, hnd, hch⟩ := (mem_L s).mp hs
    refine ⟨by simp [hu], ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_map] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      exact (hfit p hp).2
    · refine List.Nodup.map_on ?_ hnd
      intro a ha b hb hab
      have h1 := (hfit a ha).1
      have h2 := (hfit b hb).1
      obtain ⟨a1, a2, a3⟩ := a
      obtain ⟨b1, b2, b3⟩ := b
      simp only [tr, Prod.mk.injEq] at hab h1 h2 ⊢
      omega
    · rw [List.isChain_map]
      exact hch.imp_of_mem_imp fun a b ha hb h =>
        (adj_tr x a b (hfit a ha).1 (hfit b hb).1).mpr h

lemma injOn_D (n : ℕ) : Set.InjOn (fun xs : NP × List NP => xs.2.map (tr xs.1))
    (D n : Set (NP × List NP)) := by
  rintro ⟨x, s⟩ h1 ⟨y, t⟩ h2 he
  simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at h1 h2 he
  obtain ⟨u, hu, rfl, -⟩ := (mem_L s).mp h1.1.2
  obtain ⟨v, hv, rfl, -⟩ := (mem_L t).mp h2.1.2
  have hl := congrArg List.getLast? he
  simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append,
    List.getLast?_singleton, Option.some_or, Option.some.injEq] at hl
  have hxy : x = y := by
    obtain ⟨a, b, c⟩ := x; obtain ⟨d, e, f⟩ := y
    simp only [tr, O, Prod.mk.injEq] at hl ⊢; omega
  subst hxy
  refine Prod.ext rfl ?_
  have hfx := h1.2
  have hfy := h2.2
  have key : ∀ r : List NP, Fits n x r → (r.map (tr x)).map (untr x) = r := by
    intro r hr
    rw [List.map_map]
    conv_rhs => rw [← List.map_id r]
    refine List.map_congr_left fun p hp => ?_
    have h := (hr p hp).1
    obtain ⟨a, b, c⟩ := p
    simp only [Function.comp, tr, untr, id, Prod.mk.injEq] at h ⊢
    omega
  rw [← key _ hfx, ← key _ hfy, he]

def spanN (l : List NP) (f : NP → ℕ) : ℕ :=
  l.foldl (fun a p => max a (f p)) 6 - l.foldl (fun a p => min a (f p)) 6

def cnt (n : ℕ) (l : List NP) : ℕ :=
  (n - spanN l (·.1)) * (n - spanN l (·.2.1)) * (n - spanN l (·.2.2))

lemma le_foldl_min (f : NP → ℕ) (t : ℕ) : ∀ (l : List NP) (a : ℕ),
    t ≤ l.foldl (fun a p => min a (f p)) a ↔ t ≤ a ∧ ∀ p ∈ l, t ≤ f p := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons q l ih => intro a; rw [List.foldl_cons, ih]; simp [and_assoc]

lemma foldl_max_lt (f : NP → ℕ) (t : ℕ) : ∀ (l : List NP) (a : ℕ),
    l.foldl (fun a p => max a (f p)) a < t ↔ a < t ∧ ∀ p ∈ l, f p < t := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons q l ih => intro a; rw [List.foldl_cons, ih]; simp [and_assoc]

lemma card_coord (n : ℕ) (s : List NP) (f : NP → ℕ) :
    ((Finset.range n).filter fun t => ∀ p ∈ s, 6 ≤ t + f p ∧ t + f p - 6 < n).card =
      n - spanN s f := by
  set lo := s.foldl (fun a p => min a (f p)) 6
  set hi := s.foldl (fun a p => max a (f p)) 6
  have hlo : lo ≤ 6 := ((le_foldl_min f lo s 6).mp le_rfl).1
  have hhi : 6 ≤ hi := by
    by_contra h
    exact absurd ((foldl_max_lt f 6 s 6).mp (by omega)).1 (lt_irrefl 6)
  have key : (Finset.range n).filter (fun t => ∀ p ∈ s, 6 ≤ t + f p ∧ t + f p - 6 < n) =
      Finset.Ico (6 - lo) (n + 6 - hi) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨ht, h⟩
      have h1 : 6 - t ≤ lo := (le_foldl_min f (6 - t) s 6).mpr ⟨by omega, fun p hp => by
        have := h p hp; omega⟩
      have h2 : hi < n + 6 - t := (foldl_max_lt f (n + 6 - t) s 6).mpr ⟨by omega, fun p hp => by
        have := h p hp; omega⟩
      omega
    · rintro ⟨h1, h2⟩
      have h1' := ((le_foldl_min f (6 - t) s 6).mp (by omega)).2
      have h2' := ((foldl_max_lt f (n + 6 - t) s 6).mp (by omega)).2
      refine ⟨by omega, fun p hp => ?_⟩
      have := h1' p hp; have := h2' p hp
      omega
  rw [key, Nat.card_Ico]
  unfold spanN
  omega

lemma card_fits (n : ℕ) (s : List NP) :
    ((box n).filter fun x => Fits n x s).card = cnt n s := by
  have e : (box n).filter (fun x => Fits n x s) =
      ((Finset.range n).filter fun t => ∀ p ∈ s, 6 ≤ t + p.1 ∧ t + p.1 - 6 < n) ×ˢ
      (((Finset.range n).filter fun t => ∀ p ∈ s, 6 ≤ t + p.2.1 ∧ t + p.2.1 - 6 < n) ×ˢ
       ((Finset.range n).filter fun t => ∀ p ∈ s, 6 ≤ t + p.2.2 ∧ t + p.2.2 - 6 < n)) := by
    ext ⟨a, b, c⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter, box, Finset.mem_product, Finset.mem_product]
    simp only [Fits, IsCell, tr, Finset.mem_range]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, h⟩
      exact ⟨⟨ha, fun p hp => ⟨(h p hp).1.1, (h p hp).2.1⟩⟩, ⟨hb, fun p hp => ⟨(h p hp).1.2.1,
        (h p hp).2.2.1⟩⟩, ⟨hc, fun p hp => ⟨(h p hp).1.2.2, (h p hp).2.2.2⟩⟩⟩
    · rintro ⟨⟨ha, h1⟩, ⟨hb, h2⟩, ⟨hc, h3⟩⟩
      exact ⟨⟨ha, hb, hc⟩, fun p hp => ⟨⟨(h1 p hp).1, (h2 p hp).1, (h3 p hp).1⟩,
        ⟨(h1 p hp).2, (h2 p hp).2, (h3 p hp).2⟩⟩⟩
  rw [e, Finset.card_product, Finset.card_product, card_coord, card_coord, card_coord, cnt,
    mul_assoc]

theorem walkCount_eq (n : ℕ) : walkCount n = (L.map (cnt n)).sum := by
  unfold walkCount
  rw [walks_eq, (injOn_D n).ncard_image, Set.ncard_coe_finset, D,
    Finset.card_filter, Finset.sum_product_right, ← List.sum_toFinset _ nodup_L]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← card_fits, Finset.card_filter]

def flag (l : List NP) : ℕ :=
  if spanN l (·.1) ≤ 6 ∧ spanN l (·.2.1) ≤ 6 ∧ spanN l (·.2.2) ≤ 6 then 0 else 1

def row (l : List NP) : List ℕ := ((List.range 10).map fun n => cnt n l) ++ [flag l]


lemma row_len (l : List NP) : (row l).length = 11 := by simp [row]

lemma foldl_getD (i : ℕ) : ∀ (Ls : List (List NP)) (acc : List ℕ), acc.length = 11 →
    (Ls.foldl (fun acc l => List.zipWith (· + ·) acc (row l)) acc).getD i 0 =
      acc.getD i 0 + (Ls.map fun l => (row l).getD i 0).sum := by
  intro Ls
  induction Ls with
  | nil => intro acc _; simp
  | cons l Ls ih =>
    intro acc hacc
    rw [List.foldl_cons, ih _ (by simp [hacc, row_len]), List.map_cons, List.sum_cons]
    have : (List.zipWith (· + ·) acc (row l)).getD i 0 = acc.getD i 0 + (row l).getD i 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
      rcases Nat.lt_or_ge i 11 with h | h
      · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [row_len]; omega)]
        simp
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [row_len]; omega)]
        simp
    rw [this]; ring

def valsP (k : ℕ) (m : List NP) : List ℕ :=
  (extN k m).foldl (fun acc l => List.zipWith (· + ·) acc (row l)) (List.replicate 11 0)

/-- Totals after a straight second move, and after a turn. -/
def Ss : List ℕ := [0, 0, 0, 564, 4840, 17136, 40968, 79697, 136808, 215811, 0]
def Ts : List ℕ := [0, 0, 8, 915, 6170, 19393, 43842, 82847, 139762, 217941, 0]
def V : List ℕ := [0, 0, 192, 25344, 177120, 568248, 1298016, 2466510, 4175136, 6525450, 0]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP00 : valsP 4 [stepN (stepN O 0) 0, stepN O 0, O] = Ss := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP02 : valsP 4 [stepN (stepN O 0) 2, stepN O 0, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP03 : valsP 4 [stepN (stepN O 0) 3, stepN O 0, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP04 : valsP 4 [stepN (stepN O 0) 4, stepN O 0, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP05 : valsP 4 [stepN (stepN O 0) 5, stepN O 0, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP11 : valsP 4 [stepN (stepN O 1) 1, stepN O 1, O] = Ss := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP12 : valsP 4 [stepN (stepN O 1) 2, stepN O 1, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP13 : valsP 4 [stepN (stepN O 1) 3, stepN O 1, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP14 : valsP 4 [stepN (stepN O 1) 4, stepN O 1, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP15 : valsP 4 [stepN (stepN O 1) 5, stepN O 1, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP20 : valsP 4 [stepN (stepN O 2) 0, stepN O 2, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP21 : valsP 4 [stepN (stepN O 2) 1, stepN O 2, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP22 : valsP 4 [stepN (stepN O 2) 2, stepN O 2, O] = Ss := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP24 : valsP 4 [stepN (stepN O 2) 4, stepN O 2, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP25 : valsP 4 [stepN (stepN O 2) 5, stepN O 2, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP30 : valsP 4 [stepN (stepN O 3) 0, stepN O 3, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP31 : valsP 4 [stepN (stepN O 3) 1, stepN O 3, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP33 : valsP 4 [stepN (stepN O 3) 3, stepN O 3, O] = Ss := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP34 : valsP 4 [stepN (stepN O 3) 4, stepN O 3, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP35 : valsP 4 [stepN (stepN O 3) 5, stepN O 3, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP40 : valsP 4 [stepN (stepN O 4) 0, stepN O 4, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP41 : valsP 4 [stepN (stepN O 4) 1, stepN O 4, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP42 : valsP 4 [stepN (stepN O 4) 2, stepN O 4, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP43 : valsP 4 [stepN (stepN O 4) 3, stepN O 4, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP44 : valsP 4 [stepN (stepN O 4) 4, stepN O 4, O] = Ss := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP50 : valsP 4 [stepN (stepN O 5) 0, stepN O 5, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP51 : valsP 4 [stepN (stepN O 5) 1, stepN O 5, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP52 : valsP 4 [stepN (stepN O 5) 2, stepN O 5, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP53 : valsP 4 [stepN (stepN O 5) 3, stepN O 5, O] = Ts := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem vP55 : valsP 4 [stepN (stepN O 5) 5, stepN O 5, O] = Ss := by decide +kernel

lemma valsP_getD (k : ℕ) (m : List NP) (i : ℕ) : (valsP k m).getD i 0 =
    ((extN k m).map fun l => (row l).getD i 0).sum := by
  rw [valsP, foldl_getD i _ _ (by simp)]
  have : (List.replicate 11 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  rw [this, zero_add]

lemma sum_ext_succ (k : ℕ) (p : NP) (m : List NP) (g : List NP → ℕ) :
    ((extN (k + 1) (p :: m)).map g).sum = ((List.range 6).map fun e =>
      if stepN p e ∈ p :: m then 0 else ((extN k (stepN p e :: p :: m)).map g).sum).sum := by
  show (((List.range 6).flatMap fun e => if stepN p e ∈ p :: m then [] else
    extN k (stepN p e :: p :: m)).map g).sum = _
  simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp

set_option maxRecDepth 100000 in
lemma branch0 (i : ℕ) : ((extN 5 [stepN O 0, O]).map fun l => (row l).getD i 0).sum =
    Ss.getD i 0 + 4 * Ts.getD i 0 := by
  rw [sum_ext_succ, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP00]
  rw [if_pos (by simp [stepN, O])]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP02]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP03]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP04]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP05]
  ring

set_option maxRecDepth 100000 in
lemma branch1 (i : ℕ) : ((extN 5 [stepN O 1, O]).map fun l => (row l).getD i 0).sum =
    Ss.getD i 0 + 4 * Ts.getD i 0 := by
  rw [sum_ext_succ, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [if_pos (by simp [stepN, O])]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP11]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP12]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP13]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP14]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP15]
  ring

set_option maxRecDepth 100000 in
lemma branch2 (i : ℕ) : ((extN 5 [stepN O 2, O]).map fun l => (row l).getD i 0).sum =
    Ss.getD i 0 + 4 * Ts.getD i 0 := by
  rw [sum_ext_succ, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP20]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP21]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP22]
  rw [if_pos (by simp [stepN, O])]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP24]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP25]
  ring

set_option maxRecDepth 100000 in
lemma branch3 (i : ℕ) : ((extN 5 [stepN O 3, O]).map fun l => (row l).getD i 0).sum =
    Ss.getD i 0 + 4 * Ts.getD i 0 := by
  rw [sum_ext_succ, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP30]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP31]
  rw [if_pos (by simp [stepN, O])]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP33]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP34]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP35]
  ring

set_option maxRecDepth 100000 in
lemma branch4 (i : ℕ) : ((extN 5 [stepN O 4, O]).map fun l => (row l).getD i 0).sum =
    Ss.getD i 0 + 4 * Ts.getD i 0 := by
  rw [sum_ext_succ, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP40]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP41]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP42]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP43]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP44]
  rw [if_pos (by simp [stepN, O])]
  ring

set_option maxRecDepth 100000 in
lemma branch5 (i : ℕ) : ((extN 5 [stepN O 5, O]).map fun l => (row l).getD i 0).sum =
    Ss.getD i 0 + 4 * Ts.getD i 0 := by
  rw [sum_ext_succ, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP50]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP51]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP52]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP53]
  rw [if_pos (by simp [stepN, O])]
  rw [if_neg (by simp [stepN, O]), ← valsP_getD, vP55]
  ring

lemma stepO_ne (d : ℕ) : stepN O d ∉ [O] := by
  rcases d with _|_|_|_|_|_|d <;> simp [stepN, O]

lemma BV (i : ℕ) : 6 * (Ss.getD i 0 + 4 * Ts.getD i 0) = V.getD i 0 := by
  rcases i with _|_|_|_|_|_|_|_|_|_|_|i <;> simp [Ss, Ts, V]

set_option maxRecDepth 100000 in
lemma vals_getD (i : ℕ) : V.getD i 0 = (L.map fun l => (row l).getD i 0).sum := by
  rw [L, sum_ext_succ, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [if_neg (stepO_ne 0), if_neg (stepO_ne 1), if_neg (stepO_ne 2), if_neg (stepO_ne 3),
    if_neg (stepO_ne 4), if_neg (stepO_ne 5), branch0, branch1, branch2, branch3, branch4,
    branch5, ← BV]
  ring

lemma row_cnt (n : ℕ) (hn : n < 10) (l : List NP) : (row l).getD n 0 = cnt n l := by
  rw [row, List.getD_append _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hn]

lemma row_flag (l : List NP) : (row l).getD 10 0 = flag l := by
  rw [row, List.getD_append_right _ _ _ _ (by simp)]
  simp

def S (n : ℕ) : ℕ := (L.map (cnt n)).sum

lemma S_small (n : ℕ) (hn : n < 10) : S n = V.getD n 0 := by
  rw [vals_getD, S]
  congr 1
  exact List.map_congr_left fun l _ => (row_cnt n hn l).symm

lemma spans_L : ∀ l ∈ L, spanN l (·.1) ≤ 6 ∧ spanN l (·.2.1) ≤ 6 ∧ spanN l (·.2.2) ≤ 6 := by
  have h0 : (L.map flag).sum = 0 := by
    have := vals_getD 10
    rw [← List.map_congr_left fun l _ => row_flag l]
    exact this.symm
  intro l hl
  have : flag l = 0 := by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := flag) hl)
    omega
  unfold flag at this
  split_ifs at this with h
  exact h

lemma cnt_rec (k : ℕ) (l : List NP)
    (h : spanN l (·.1) ≤ 6 ∧ spanN l (·.2.1) ≤ 6 ∧ spanN l (·.2.2) ≤ 6) :
    (cnt (k + 10) l : ℤ) = 4 * cnt (k + 9) l - 6 * cnt (k + 8) l + 4 * cnt (k + 7) l -
      cnt (k + 6) l := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold cnt
  push_cast [Nat.cast_sub (by omega : spanN l (·.1) ≤ k + 10),
    Nat.cast_sub (by omega : spanN l (·.2.1) ≤ k + 10),
    Nat.cast_sub (by omega : spanN l (·.2.2) ≤ k + 10),
    Nat.cast_sub (by omega : spanN l (·.1) ≤ k + 9),
    Nat.cast_sub (by omega : spanN l (·.2.1) ≤ k + 9),
    Nat.cast_sub (by omega : spanN l (·.2.2) ≤ k + 9),
    Nat.cast_sub (by omega : spanN l (·.1) ≤ k + 8),
    Nat.cast_sub (by omega : spanN l (·.2.1) ≤ k + 8),
    Nat.cast_sub (by omega : spanN l (·.2.2) ≤ k + 8),
    Nat.cast_sub (by omega : spanN l (·.1) ≤ k + 7),
    Nat.cast_sub (by omega : spanN l (·.2.1) ≤ k + 7),
    Nat.cast_sub (by omega : spanN l (·.2.2) ≤ k + 7),
    Nat.cast_sub (by omega : spanN l (·.1) ≤ k + 6),
    Nat.cast_sub (by omega : spanN l (·.2.1) ≤ k + 6),
    Nat.cast_sub (by omega : spanN l (·.2.2) ≤ k + 6)]
  ring

lemma S_rec (k : ℕ) : (S (k + 10) : ℤ) = 4 * S (k + 9) - 6 * S (k + 8) + 4 * S (k + 7) -
    S (k + 6) := by
  unfold S
  have := spans_L
  generalize L = Ls at *
  induction Ls with
  | nil => simp
  | cons l Ls ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih (fun l hl => this l (List.mem_cons_of_mem _ hl)),
      cnt_rec k l (this l List.mem_cons_self)]
    ring

end OMA.A187168C2

namespace OMA.A187168C2Parent

open OMA.S_oeis_a187168_c2

-- The former edition's proof, from upstream main (proofs/oeis-a187168.lean), namespaces renamed.
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem parent_main :
    (∀ n : ℕ, lag 0 n - 4*lag 1 n + 6*lag 2 n - 4*lag 3 n + lag 4 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+10) = 4*sequence (k+9) - 6*sequence (k+8) + 4*sequence (k+7) - sequence (k+6)) := by
  have h : shapes.all fun w => w.2.1 ≤ 6 ∧ w.2.2.1 ≤ 6 ∧ w.2.2.2 ≤ 6 := by decide +kernel
  constructor <;> intro n
  case' left =>
    rcases n with _|_|_|_|_|_|_|_|_|_|k <;> try decide +kernel
    simp [lag,numerator]
  all_goals
    unfold S_oeis_a187168_c2.sequence
    generalize shapes = L at *
    induction L with
    | nil => simp
    | cons w L ih =>
      simp at *
      simp (disch := omega) [placed,Nat.cast_sub]
      linarith [ih h.2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seq_small : [sequence 0, sequence 1, sequence 2, sequence 3, sequence 4, sequence 5,
    sequence 6, sequence 7, sequence 8, sequence 9] =
    [0, 0, 192, 25344, 177120, 568248, 1298016, 2466510, 4175136, 6525450] := by
  decide +kernel

end OMA.A187168C2Parent

namespace OMA.A187168C2

open OMA.S_oeis_a187168_c2 OMA.A187168C2Parent

theorem walk_seq : ∀ n : ℕ, (walkCount n : ℤ) = sequence n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [walkCount_eq]
    change ((S n : ℕ) : ℤ) = _
    rcases Nat.lt_or_ge n 10 with h | h
    · rw [S_small n h]
      have := seq_small
      simp only [List.cons.injEq] at this
      interval_cases n <;> simp [this, V]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      rw [S_rec k, parent_main.2 k]
      have e : ∀ j, j < k + 10 → ((S j : ℕ) : ℤ) = sequence j := fun j hj => by
        rw [← ih j hj, walkCount_eq]; rfl
      rw [e (k+9) (by omega), e (k+8) (by omega), e (k+7) (by omega), e (k+6) (by omega)]

end OMA.A187168C2

open OMA.S_oeis_a187168_c2 OMA.A187168C2 OMA.A187168C2Parent PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a187168_c2.main := by
  refine ⟨parent_main, ?_, ?_⟩
  · have hD : ∀ g : PowerSeries ℤ, g * (1 - X) ^ 4 =
        g - C (4 : ℤ) * (g * X ^ 1) + C (6 : ℤ) * (g * X ^ 2) - C (4 : ℤ) * (g * X ^ 3) +
          g * X ^ 4 := by
      intro g; simp only [map_ofNat]; ring
    have hN : (6 * X ^ 2 * (32 + 4096 * X + 12816 * X ^ 2 + 1844 * X ^ 3 - 2240 * X ^ 4 +
        133 * X ^ 5 + 220 * X ^ 6 + 25 * X ^ 7) : PowerSeries ℤ) =
        C (192 : ℤ) * X ^ 2 + C (24576 : ℤ) * X ^ 3 + C (76896 : ℤ) * X ^ 4 +
          C (11064 : ℤ) * X ^ 5 - C (13440 : ℤ) * X ^ 6 + C (798 : ℤ) * X ^ 7 +
          C (1320 : ℤ) * X ^ 8 + C (150 : ℤ) * X ^ 9 := by
      simp only [map_ofNat]; ring
    rw [hD, hN]
    ext n
    have hl := parent_main.1 n
    simp only [lag, tsub_zero] at hl
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C, walk_seq]
    simp only [zero_le, if_true] at hl
    rw [hl]
    unfold numerator
    rcases n with _|_|_|_|_|_|_|_|_|_|k <;> simp
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    rw [walk_seq, walk_seq, walk_seq, walk_seq, walk_seq, parent_main.2 k]
    rfl
