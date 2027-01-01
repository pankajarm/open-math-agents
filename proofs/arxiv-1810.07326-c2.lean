import OMAStatements.S_arxiv_1810_07326_c2
import Mathlib

namespace OSeqTwo
open OMA.S_arxiv_1810_07326_c2 Finset

abbrev M2 := Fin 2 → ℕ

lemma mem_f {S : Finset M2} {i : ℕ} {x : M2} : x ∈ S.filter (fun x => ∑ j, x j = i) ↔ x ∈ S ∧ x 0 + x 1 = i := by
  rw [mem_filter, Fin.sum_univ_two]

lemma ext2 {x y : M2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

lemma f_le (S : Finset M2) (i : ℕ) : fvec S i ≤ i + 1 := by
  rw [← card_range (i + 1)]
  refine card_le_card_of_injOn (fun x => x 0) ?_ ?_
  · intro x hx
    have := (mem_f.1 hx).2
    simp; omega
  · intro x hx y hy h
    have h1 := (mem_f.1 hx).2; have h2 := (mem_f.1 hy).2
    simp only at h
    exact ext2 h (by omega)

lemma f_step {S : Finset M2} (hS : IsLowerSet (S : Set M2)) {i : ℕ} (h : fvec S i ≤ i) : fvec S (i + 1) ≤ fvec S i := by
  obtain ⟨j, hj, hjS⟩ : ∃ j ≤ i, (![j, i - j] : M2) ∉ S := by
    by_contra hh
    push Not at hh
    have : i + 1 ≤ fvec S i := by
      rw [← card_range (i + 1)]
      refine card_le_card_of_injOn (fun j => (![j, i - j] : M2)) ?_ ?_
      · intro j hj
        have hj := mem_range.1 hj
        exact mem_f.2 ⟨hh j (by omega), by simp; omega⟩
      · intro a _ b _ h
        have := congrFun h 0; simpa using this
    omega
  have low : ∀ x ∈ S, ∀ a b, a ≤ x 0 → b ≤ x 1 → (![a, b] : M2) ∈ S := by
    intro x hx a b ha hb
    refine hS (a := x) ?_ hx
    intro k; fin_cases k <;> simpa
  refine card_le_card_of_injOn (fun x => if x 0 ≤ j then (![x 0, x 1 - 1] : M2) else ![x 0 - 1, x 1]) ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_f.1 hx
    simp only
    split_ifs with h3
    · exact mem_f.2 ⟨low x h1 _ _ le_rfl (by omega), by simp; omega⟩
    · exact mem_f.2 ⟨low x h1 _ _ (by omega) le_rfl, by simp; omega⟩
  · have nj : ∀ x ∈ S, x 0 + x 1 = i + 1 → x 0 ≠ j ∧ x 0 ≠ j + 1 := by
      intro x hx hs
      constructor
      · intro e; exact hjS (low x hx _ _ (by omega) (by omega))
      · intro e; exact hjS (low x hx _ _ (by omega) (by omega))
    intro x hx y hy h
    obtain ⟨h1, h2⟩ := mem_f.1 hx
    obtain ⟨h3, h4⟩ := mem_f.1 hy
    have n1 := nj x h1 h2; have n2 := nj y h3 h4
    simp only at h
    split_ifs at h with c1 c2 c2
    · have a := congrFun h 0; simp at a; exact ext2 a (by omega)
    · have a := congrFun h 0; simp at a; omega
    · have a := congrFun h 0; simp at a; omega
    · have a := congrFun h 0; simp at a; exact ext2 (by omega) (by omega)

/-- number of elements of `D` above `c` -/
def N (D : Finset ℕ) (c : ℕ) : ℕ := (D.filter (c < ·)).card

lemma N_succ (D : Finset ℕ) (c : ℕ) : N D c = N D (c + 1) + if c + 1 ∈ D then 1 else 0 := by
  have h : D.filter (c < ·) = D.filter (c + 1 < ·) ∪ D.filter (· = c + 1) := by
    ext x; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge (c + 1) x with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, by omega⟩
  rw [N, h, card_union_of_disjoint, N]
  · congr 1
    rw [filter_eq']; split_ifs <;> simp
  · rw [disjoint_left]; intro x hx hy
    have := (mem_filter.1 hx).2; have := (mem_filter.1 hy).2; omega

lemma N_step (D : Finset ℕ) (c k : ℕ) : N D c ≤ N D (c + k) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := N_succ D (c + k)
    change N D c ≤ N D (c + k + 1) + (k + 1)
    split_ifs at this <;> omega

/-- the staircase-like multicomplex of `D` -/
def T (D : Finset ℕ) : Finset M2 :=
  ((range D.card ×ˢ range (D.sup id)).filter fun p => p.1 < N D p.2).image fun p => (![p.1, p.2] : M2)

lemma mem_T {D : Finset ℕ} {x : M2} : x ∈ T D ↔ x 0 < N D (x 1) := by
  simp only [T, mem_image, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨p, ⟨-, h⟩, rfl⟩; simpa using h
  · intro h
    refine ⟨(x 0, x 1), ⟨⟨h.trans_le (card_filter_le _ _), ?_⟩, h⟩, ext2 (by simp) (by simp)⟩
    have : 0 < N D (x 1) := by omega
    obtain ⟨e, he⟩ := card_pos.1 this
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact lt_of_lt_of_le h2 (le_sup (f := id) h1)

lemma T_lower (D : Finset ℕ) : IsLowerSet (T D : Set M2) := by
  intro x y hyx hx
  rw [mem_coe, mem_T] at *
  have h0 : y 0 ≤ x 0 := hyx 0
  have h1 : y 1 ≤ x 1 := hyx 1
  have : N D (x 1) ≤ N D (y 1) := card_le_card fun e he => by
    obtain ⟨a, b⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨a, by omega⟩
  omega

lemma T_card (D : Finset ℕ) : (T D).card = ∑ e ∈ D, e := by
  rw [T, card_image_of_injective _ (by
    intro p q h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    exact Prod.ext (by simpa using h0) (by simpa using h1)), card_filter, sum_product_right]
  have h1 : ∀ c ∈ range (D.sup id), (∑ j ∈ range D.card, if j < N D c then 1 else 0) = ∑ e ∈ D, if c < e then 1 else 0 := by
    intro c _
    rw [← card_filter, ← card_filter]
    have : (range D.card).filter (· < N D c) = range (N D c) := by
      ext j; simp only [mem_filter, mem_range]
      have : N D c ≤ D.card := card_filter_le _ _
      omega
    rw [this, card_range]; rfl
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter]
  have : (range (D.sup id)).filter (· < e) = range e := by
    ext j; simp only [mem_filter, mem_range]
    have : e ≤ D.sup id := le_sup (f := id) he
    omega
  rw [this, card_range]

/-- key relation between `f`-vector and columns -/
lemma rel (D : Finset ℕ) (c j : ℕ) : j < fvec (T D) (c + j) ↔ j < N D c := by
  constructor
  · intro h
    by_contra hn
    have : fvec (T D) (c + j) ≤ (Ioc c (c + j)).card := by
      refine card_le_card_of_injOn (fun x => x 1) ?_ ?_
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_f.1 hx
        rw [mem_T] at h1
        simp only [coe_Ioc, Set.mem_Ioc]
        constructor
        · by_contra hc
          have := N_step D (x 1) (c - x 1)
          rw [show x 1 + (c - x 1) = c by omega] at this
          omega
        · omega
      · intro x hx y hy h
        have h1 := (mem_f.1 hx).2; have h2 := (mem_f.1 hy).2
        simp only at h
        exact ext2 (by omega) h
    simp at this; omega
  · intro h
    have : (range (j + 1)).card ≤ fvec (T D) (c + j) := by
      refine card_le_card_of_injOn (fun k => (![j - k, c + k] : M2)) ?_ ?_
      · intro k hk
        have hk := mem_range.1 hk
        refine mem_f.2 ⟨mem_T.2 ?_, by simp; omega⟩
        have := N_step D c k
        simp; omega
      · intro a _ b _ h
        have := congrFun h 1; simpa using this
    simp at this; omega

lemma inj {D D' : Finset ℕ} (h0 : 0 ∉ D) (h0' : 0 ∉ D') (h : fvec (T D) = fvec (T D')) : D = D' := by
  have hN : ∀ c, N D c = N D' c := by
    intro c
    have : ∀ j, j < N D c ↔ j < N D' c := fun j => by rw [← rel, ← rel, h]
    have a := this (N D c); have b := this (N D' c)
    omega
  ext e
  rcases e with _ | c
  · simp [h0, h0']
  · have a := N_succ D c; have b := N_succ D' c
    rw [hN, hN (c + 1)] at a
    by_cases h1 : c + 1 ∈ D <;> by_cases h2 : c + 1 ∈ D' <;> simp [h1, h2] at a b ⊢ <;> omega

lemma card_eq_of_f {S S' : Finset M2} (h : fvec S = fvec S') : S.card = S'.card := by
  have key : ∀ (U : Finset M2) (B : ℕ), (∀ x ∈ U, x 0 + x 1 < B) → U.card = ∑ i ∈ range B, fvec U i := by
    intro U B hB
    refine card_eq_sum_card_fiberwise (f := fun x : M2 => ∑ j, x j) (t := range B) ?_
    intro x hx
    have := hB x hx
    change (∑ j, x j) ∈ (range B : Set ℕ)
    rw [mem_coe, mem_range, Fin.sum_univ_two]; exact this
  set B := (S ∪ S').sup (fun x => x 0 + x 1) + 1
  have hb : ∀ x ∈ S ∪ S', x 0 + x 1 < B := fun x hx =>
    Nat.lt_succ_of_le (le_sup (f := fun x : M2 => x 0 + x 1) hx)
  rw [key S B fun x hx => hb x (mem_union_left _ hx), key S' B fun x hx => hb x (mem_union_right _ hx), h]

lemma seg {P : ℕ → Prop} [DecidablePred P] {m : ℕ} (hd : ∀ j, P (j + 1) → P j) (hm : ∀ j, P j → j < m) (j : ℕ) :
    j < ((range m).filter P).card ↔ P j := by
  have down : ∀ k j, P (j + k) → P j := by
    intro k; induction k with
    | zero => intro j h; exact h
    | succ k ih => intro j h; exact ih j (hd _ h)
  constructor
  · intro h
    by_contra hj
    have : (range m).filter P ⊆ range j := by
      intro k hk
      have hk := (mem_filter.1 hk).2
      rw [mem_range]; by_contra hc
      exact hj (down (k - j) j (by rwa [show j + (k - j) = k by omega]))
    have := card_le_card this
    rw [card_range] at this; omega
  · intro h
    have : range (j + 1) ⊆ (range m).filter P := by
      intro k hk
      have hk := mem_range.1 hk
      have := down (j - k) k (by rwa [show k + (j - k) = j by omega])
      exact mem_filter.2 ⟨mem_range.2 (hm k this), this⟩
    have := card_le_card this
    rw [card_range] at this; omega

lemma surj {S : Finset M2} (hS : IsLowerSet (S : Set M2)) : ∃ D : Finset ℕ, 0 ∉ D ∧ fvec (T D) = fvec S := by
  set h := fvec S with hh
  have ha : ∀ i, h i ≤ i + 1 := f_le S
  have hb : ∀ i, h i ≤ i → h (i + 1) ≤ h i := fun i hi => f_step hS hi
  have hc : ∀ i, h i ≤ S.card := fun i => card_filter_le _ _
  set K := S.sup (fun x => x 0 + x 1) + 1 with hK
  have hz : ∀ i, K ≤ i → h i = 0 := by
    intro i hi
    rw [hh, fvec, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_f.1 hx
    have := le_sup (f := fun x : M2 => x 0 + x 1) h1
    omega
  let N' : ℕ → ℕ := fun c => ((range S.card).filter fun j => j < h (c + j)).card
  have hN' : ∀ c j, j < N' c ↔ j < h (c + j) := fun c j =>
    seg (P := fun j => j < h (c + j)) (fun j hj => by
      by_contra hn
      have := hb (c + j) (by omega)
      rw [← add_assoc] at hj; omega) (fun j hj => hj.trans_le (hc _)) j
  have s1 : ∀ c, N' (c + 1) ≤ N' c := by
    intro c
    by_contra hn
    have h1 := (hN' (c + 1) (N' c)).1 (by omega)
    have h2 := mt (hN' c (N' c)).2 (lt_irrefl _)
    have := hb (c + N' c) (by omega)
    rw [show c + 1 + N' c = c + N' c + 1 by ring] at h1; omega
  have s2 : ∀ c, N' c ≤ N' (c + 1) + 1 := by
    intro c
    by_contra hn
    have h1 := (hN' c (N' (c + 1) + 1)).1 (by omega)
    have h2 := mt (hN' (c + 1) (N' (c + 1))).2 (lt_irrefl _)
    rw [show c + (N' (c + 1) + 1) = c + 1 + N' (c + 1) by ring] at h1; omega
  have s3 : ∀ c, K ≤ c → N' c = 0 := by
    intro c hc
    by_contra hn
    have := (hN' c 0).1 (by omega)
    rw [hz _ (by omega)] at this; omega
  set D := ((range K).filter fun c => N' (c + 1) < N' c).image Nat.succ with hD
  have mD : ∀ c, c + 1 ∈ D ↔ N' (c + 1) < N' c := by
    intro c
    simp only [hD, mem_image, mem_filter, mem_range, Nat.succ_eq_add_one, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨a, ⟨-, h⟩, rfl⟩; exact h
    · intro h
      refine ⟨c, ⟨?_, h⟩, rfl⟩
      by_contra hc
      rw [s3 c (by omega)] at h; omega
  have hND : ∀ k c, K ≤ c + k → N D c = N' c := by
    intro k
    induction k with
    | zero =>
      intro c hc
      rw [s3 c (by omega), N, card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 := ⟨e - 1, by omega⟩
      have := (mD a).1 h1
      rw [s3 a (by omega)] at this; omega
    | succ k ih =>
      intro c hc
      rw [N_succ, ih (c + 1) (by omega)]
      have a1 := s1 c; have a2 := s2 c
      by_cases h : c + 1 ∈ D
      · have := (mD c).1 h; rw [if_pos h]; omega
      · have := mt (mD c).2 h; rw [if_neg h]; omega
  refine ⟨D, by simp [hD], funext fun i => ?_⟩
  have rl : ∀ j ≤ i, (j < fvec (T D) i ↔ j < h i) := by
    intro j hj
    have := rel D (i - j) j
    rw [show i - j + j = i by omega] at this
    rw [this, hND K (i - j) (by omega), hN', show i - j + j = i by omega]
  have b1 := f_le (T D) i; have b2 := ha i
  rcases lt_trichotomy (fvec (T D) i) (h i) with h1 | h1 | h1
  · have := (rl _ (by omega)).2 h1; omega
  · exact h1
  · have := (rl _ (by omega)).1 h1; omega

end OSeqTwo

open OSeqTwo in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_07326_c2.main := by
  open OMA.S_arxiv_1810_07326_c2 in
  intro n
  have nz : ∀ l : Nat.Partition n, 0 ∉ l.parts.toFinset := by
    intro l h
    exact absurd (l.parts_pos (Multiset.mem_toFinset.1 h)) (lt_irrefl _)
  have sm : ∀ l ∈ Nat.Partition.distincts n, ∑ e ∈ l.parts.toFinset, e = n := by
    intro l hl
    have hn : l.parts.Nodup := by simpa [Nat.Partition.distincts] using hl
    have h1 := l.parts_sum
    refine Eq.trans ?_ h1
    rw [Finset.sum, Multiset.toFinset_val, hn.dedup, Multiset.map_id']
  have h : {h : ℕ → ℕ | ∃ S : Finset (Fin 2 → ℕ), IsLowerSet (S : Set (Fin 2 → ℕ)) ∧ S.card = n ∧ fvec S = h}
      = (fun l : Nat.Partition n => fvec (T l.parts.toFinset)) '' (Nat.Partition.distincts n : Set (Nat.Partition n)) := by
    ext h
    constructor
    · rintro ⟨S, hS, hn, rfl⟩
      obtain ⟨D, hD0, hD⟩ := surj hS
      have hs : ∑ e ∈ D, e = n := by rw [← T_card, card_eq_of_f hD, hn]
      refine ⟨⟨D.val, fun {i} hi => Nat.pos_of_ne_zero fun h0 => hD0 (h0 ▸ hi), ?_⟩, ?_, ?_⟩
      · rw [← hs, Finset.sum, Multiset.map_id']
      · simp [Nat.Partition.distincts, D.nodup]
      · simp only [Finset.val_toFinset]; exact hD
    · rintro ⟨l, hl, rfl⟩
      exact ⟨_, T_lower _, by rw [T_card]; exact sm l hl, rfl⟩
  rw [L, h, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro l hl m hm hlm
  have hn : l.parts.Nodup := by simpa [Nat.Partition.distincts] using hl
  have hn' : m.parts.Nodup := by simpa [Nat.Partition.distincts] using hm
  have := inj (nz l) (nz m) hlm
  apply Nat.Partition.ext
  have e := congrArg Finset.val this
  rwa [Multiset.toFinset_val, Multiset.toFinset_val, hn.dedup, hn'.dedup] at e
