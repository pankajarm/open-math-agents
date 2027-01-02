import OMAStatements.S_arxiv_2312_16052_c2
import Mathlib

namespace OMA.P_arxiv_2312_16052_c2

open OMA.S_arxiv_2312_16052_c2 List

/-! Part (i), the proof of the former edition on upstream main (PR 56778, marcusbuffett), copied with renamed namespaces. -/

namespace Par

/-- The four forbidden shapes of a length-three subsequence x y z. -/
def Bad (x y z : ℕ) : Prop :=
  (x = z ∧ x < y) ∨ (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z)

lemma bad_le {x y z : ℕ} (h : Bad x y z) : x ≤ z := by
  unfold Bad at h; omega

/-- Avoidance in terms of `Bad`. -/
def Av (w : List ℕ) : Prop := ∀ x y z : ℕ, [x, y, z] <+ w → ¬ Bad x y z

lemma avoids_iff (w : List ℕ) : Avoids w ↔ Av w := by
  unfold Avoids Av Bad
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ x y z hs hb
    rcases hb with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h1 ⟨x, y, h, hs⟩
    · exact h2 ⟨x, y, z, h, h', hs⟩
    · exact h3 ⟨x, z, y, h, h', hs⟩
    · exact h4 ⟨y, x, z, h, h', hs⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b, hab, hs⟩; exact h _ _ _ hs (Or.inl ⟨rfl, hab⟩)
    · rintro ⟨a, b, c, hab, hbc, hs⟩; exact h _ _ _ hs (Or.inr (Or.inl ⟨hab, hbc⟩))
    · rintro ⟨a, b, c, hab, hbc, hs⟩; exact h _ _ _ hs (Or.inr (Or.inr (Or.inl ⟨hab, hbc⟩)))
    · rintro ⟨a, b, c, hab, hbc, hs⟩; exact h _ _ _ hs (Or.inr (Or.inr (Or.inr ⟨hab, hbc⟩)))

lemma Av.sub {u w : List ℕ} (h : Av w) (hs : u <+ w) : Av u :=
  fun x y z hx => h x y z (hx.trans hs)

lemma av_replicate (k m : ℕ) : Av (replicate k m) := by
  intro x y z hs hb
  have hx : x = m := eq_of_mem_replicate (hs.subset (by simp))
  have hy : y = m := eq_of_mem_replicate (hs.subset (by simp))
  have hz : z = m := eq_of_mem_replicate (hs.subset (by simp))
  subst hx hy hz; unfold Bad at hb; omega

/-- Concatenating an avoiding word of large letters with an avoiding word of small
letters gives an avoiding word: in every forbidden shape the last letter is at least
the first. -/
lemma av_append {u v : List ℕ} (hu : Av u) (hv : Av v)
    (hlt : ∀ x ∈ u, ∀ y ∈ v, y < x) : Av (u ++ v) := by
  intro x y z hs hb
  obtain ⟨l₁, l₂, he, h1, h2⟩ := sublist_append_iff.mp hs
  rcases l₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, l₁⟩⟩⟩
  · simp at he; subst he; exact hv _ _ _ h2 hb
  · simp at he
    obtain ⟨rfl, rfl⟩ := he
    have := hlt x (h1.subset (by simp)) z (h2.subset (by simp))
    have := bad_le hb; omega
  · simp at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have := hlt x (h1.subset (by simp)) z (h2.subset (by simp))
    have := bad_le hb; omega
  · simp at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    exact hu _ _ _ (by simpa using h1) hb

/-- The k-regular words over the letters s+1, …, s+n. -/
def R (k s n : ℕ) (w : List ℕ) : Prop :=
  ∀ i : ℕ, w.count i = if s < i ∧ i ≤ s + n then k else 0

lemma R.mem {k s n : ℕ} {w : List ℕ} (h : R k s n w) {x : ℕ} (hx : x ∈ w) :
    s < x ∧ x ≤ s + n := by
  have := h x
  have hp : 0 < w.count x := count_pos_iff.mpr hx
  split_ifs at this with hc
  · exact hc
  · omega

def T (k s n : ℕ) : Set (List ℕ) := {w | R k s n w ∧ Av w}

lemma split_first (m : ℕ) : ∀ w : List ℕ, m ∈ w → ∃ A B, w = A ++ m :: B ∧ m ∉ A
  | [], h => by simp at h
  | a :: w, h => by
    by_cases ha : a = m
    · exact ⟨[], w, by simp [ha], by simp⟩
    · have : m ∈ w := by
        rcases mem_cons.mp h with h | h
        · exact absurd h.symm ha
        · exact h
      obtain ⟨A, B, rfl, hA⟩ := split_first m w this
      exact ⟨a :: A, B, by simp, by simp [hA, Ne.symm ha]⟩

/-- If nothing other than `c` follows a `c`, the `c`s sit at the end. -/
lemma tail_block (c : ℕ) : ∀ A : List ℕ, (∀ y, [c, y] <+ A → y = c) →
    A = A.filter (· ≠ c) ++ replicate (A.count c) c
  | [], _ => by simp
  | a :: A, h => by
    by_cases ha : a = c
    · subst ha
      have hall : ∀ y ∈ A, y = a := fun y hy =>
        h y (cons_sublist_cons.mpr (singleton_sublist.mpr hy))
      have hA : A = replicate A.length a := eq_replicate_iff.mpr ⟨rfl, hall⟩
      have hf : A.filter (· ≠ a) = [] := by
        rw [filter_eq_nil_iff]; intro y hy; simp [hall y hy]
      have hc : A.count a = A.length := count_eq_length.mpr (fun y hy => (hall y hy).symm)
      simp only [filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        if_false, hf, nil_append, count_cons_self, hc]
      conv_lhs => rw [hA]
      simp [replicate_succ]
    · have ih := tail_block c A (fun y hy => h y (hy.trans (sublist_cons_self a A)))
      have : (a :: A).count c = A.count c := by simp [count_cons, ha]
      rw [this]
      simp only [filter_cons, ne_eq, ha, not_false_eq_true, decide_true, if_true,
        cons_append]
      exact congrArg (a :: ·) ih

/-- If nothing other than `c` precedes a `c`, the `c`s sit at the front. -/
lemma head_block (c : ℕ) : ∀ B : List ℕ, (∀ y, [y, c] <+ B → y = c) →
    B = replicate (B.count c) c ++ B.filter (· ≠ c)
  | [], _ => by simp
  | b :: B, h => by
    by_cases hb : b = c
    · subst hb
      have ih := head_block b B (fun y hy => h y (hy.trans (sublist_cons_self b B)))
      simp only [count_cons_self, replicate_succ, filter_cons, ne_eq,
        not_true_eq_false, decide_false, Bool.false_eq_true, if_false, cons_append]
      exact congrArg (b :: ·) ih
    · have hc : c ∉ B := fun hc =>
        hb (h b (cons_sublist_cons.mpr (singleton_sublist.mpr hc)))
      have h0 : (b :: B).count c = 0 := count_eq_zero.mpr (by simp [hc, Ne.symm hb])
      rw [h0]
      have hf : (b :: B).filter (· ≠ c) = b :: B := by
        rw [filter_eq_self]; intro y hy
        rcases mem_cons.mp hy with rfl | hy
        · simp [hb]
        · simp [show y ≠ c from fun e => hc (e ▸ hy)]
      rw [replicate_zero, nil_append, hf]


/-- The tail that follows the block `u` in the second family. -/
def suf (k m j : ℕ) : List ℕ :=
  replicate (k - 1 - j) (m + 1) ++ replicate k m ++ replicate (j + 1) (m + 1)

lemma not_sub_last (m c : ℕ) (P : List ℕ) (h : [m, m + 1, m] <+ P ++ replicate c (m + 1)) :
    [m, m + 1, m] <+ P := by
  obtain ⟨l₁, l₂, he, h1, h2⟩ := sublist_append_iff.mp h
  obtain ⟨r, -, rfl⟩ := sublist_replicate_iff.mp h2
  rcases r with _ | r
  · simpa [he] using h1
  · have := congrArg getLast? he
    simp [getLast?_append, getLast?_replicate] at this

lemma not_sub_first (m a b : ℕ) :
    ¬ [m, m + 1, m] <+ replicate a (m + 1) ++ replicate b m := by
  intro h
  obtain ⟨l₁, l₂, he, h1, h2⟩ := sublist_append_iff.mp h
  obtain ⟨r, -, rfl⟩ := sublist_replicate_iff.mp h1
  obtain ⟨r', -, rfl⟩ := sublist_replicate_iff.mp h2
  rcases r with _ | r
  · have : m + 1 ∈ replicate r' m := by
      simp only [replicate_zero, nil_append] at he
      rw [← he]; simp
    simp [mem_replicate] at this
  · have := congrArg head? he
    simp [replicate_succ] at this

lemma av_suf (k m j : ℕ) : Av (suf k m j) := by
  intro x y z hs hb
  have hmem : ∀ t ∈ suf k m j, t = m ∨ t = m + 1 := by
    intro t ht; simp only [suf, mem_append, mem_replicate] at ht; omega
  have hx := hmem x (hs.subset (by simp))
  have hy := hmem y (hs.subset (by simp))
  have hz := hmem z (hs.subset (by simp))
  have : x = m ∧ y = m + 1 ∧ z = m := by unfold Bad at hb; omega
  rw [this.1, this.2.1, this.2.2] at hs
  unfold suf at hs
  exact not_sub_first m _ _ (not_sub_last m _ _ hs)

lemma count_rep (i n a : ℕ) : (replicate n a).count i = if i = a then n else 0 := by
  rw [count_replicate]
  by_cases h : i = a
  · subst h; simp
  · simp [h, Ne.symm h]

lemma build1 {k s n : ℕ} {u : List ℕ} (hu : u ∈ T k (s + 1) (n + 1)) :
    u ++ replicate k (s + 1) ∈ T k s (n + 2) := by
  obtain ⟨hR, hA⟩ := hu
  refine ⟨fun i => ?_, av_append hA (av_replicate _ _) ?_⟩
  · rw [count_append, hR i, count_rep]
    split_ifs <;> omega
  · intro x hx y hy
    have := hR.mem hx
    rw [eq_of_mem_replicate hy]; omega

lemma build2 {k s n j : ℕ} (hj : j < k) {u : List ℕ} (hu : u ∈ T k (s + 2) n) :
    u ++ suf k (s + 1) j ∈ T k s (n + 2) := by
  obtain ⟨hR, hA⟩ := hu
  refine ⟨fun i => ?_, av_append hA (av_suf _ _ _) ?_⟩
  · simp only [suf, count_append, hR i, count_rep]
    split_ifs <;> omega
  · intro x hx y hy
    have := hR.mem hx
    simp only [suf, mem_append, mem_replicate] at hy; omega

lemma decomp {k s n : ℕ} (hk : 1 ≤ k) {w : List ℕ} (hw : w ∈ T k s (n + 2)) :
    (∃ u ∈ T k (s + 1) (n + 1), w = u ++ replicate k (s + 1)) ∨
      ∃ j < k, ∃ u ∈ T k (s + 2) n, w = u ++ suf k (s + 1) j := by
  obtain ⟨hR, hA⟩ := hw
  have hcm : w.count (s + 1) = k := by rw [hR]; rw [if_pos (by omega)]
  have hmw : s + 1 ∈ w := count_pos_iff.mp (by omega)
  obtain ⟨A, B, rfl, hmA⟩ := split_first (s + 1) w hmw
  have hhb : ∀ y, [y, s + 1] <+ (s + 1) :: B → y = s + 1 := by
    intro y hy
    by_contra hne
    have hyB : [y, s + 1] <+ B := by
      rcases sublist_cons_iff.mp hy with h | ⟨r, hr, -⟩
      · exact h
      · simp at hr; exact absurd hr.1 hne
    have h3 : [s + 1, y, s + 1] <+ A ++ (s + 1) :: B :=
      (cons_sublist_cons.mpr hyB).trans (sublist_append_right A _)
    have hy' : y ∈ A ++ (s + 1) :: B :=
      mem_append_right _ (mem_cons_of_mem _ (hyB.subset (by simp)))
    have := hR.mem hy'
    exact hA _ _ _ h3 (Or.inl ⟨rfl, by omega⟩)
  have hcB : ((s + 1) :: B).count (s + 1) = k := by
    have := hcm
    rw [count_append, count_eq_zero.mpr hmA] at this; omega
  obtain ⟨C, hBC, hmC⟩ : ∃ C, (s + 1) :: B = replicate k (s + 1) ++ C ∧ s + 1 ∉ C := by
    refine ⟨((s + 1) :: B).filter (· ≠ s + 1), ?_, ?_⟩
    · have := head_block (s + 1) _ hhb
      rwa [hcB] at this
    · simp [mem_filter]
  rw [hBC] at hR hA ⊢
  clear hBC hcB hhb hcm hmw B
  have hmemA : ∀ x ∈ A, s + 1 < x := by
    intro x hx
    have := hR.mem (mem_append_left _ hx)
    have : x ≠ s + 1 := fun e => hmA (e ▸ hx)
    omega
  have hrk : [s + 1] <+ replicate k (s + 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [replicate_succ]
  rcases C with _ | ⟨c, C'⟩
  · left
    refine ⟨A, ⟨fun i => ?_, hA.sub (sublist_append_left _ _)⟩, by simp⟩
    have := hR i
    rw [append_nil, count_append, count_rep] at this
    by_cases hi : i = s + 1
    · subst hi; rw [count_eq_zero.mpr hmA, if_neg (by omega)]
    · rw [if_neg hi] at this; split_ifs at this ⊢ <;> omega
  · right
    have hmemC : ∀ y ∈ c :: C', s + 1 < y := by
      intro y hy
      have := hR.mem (mem_append_right _ (mem_append_right _ hy))
      have : y ≠ s + 1 := fun e => hmC (e ▸ hy)
      omega
    have hallC : ∀ y ∈ C', y = c := by
      intro y hy
      have hs3 : [s + 1, c, y] <+ A ++ (replicate k (s + 1) ++ c :: C') := by
        have : [s + 1] ++ [c, y] <+ replicate k (s + 1) ++ c :: C' :=
          hrk.append (cons_sublist_cons.mpr (singleton_sublist.mpr hy))
        exact this.trans (sublist_append_right _ _)
      have h1 := hmemC c (by simp)
      have h2 := hmemC y (by simp [hy])
      by_contra hne
      exact hA _ _ _ hs3 (by unfold Bad; omega)
    have hcA : ∀ x ∈ A, c ≤ x := by
      intro x hx
      have hs3 : [x, s + 1, c] <+ A ++ (replicate k (s + 1) ++ c :: C') :=
        (singleton_sublist.mpr hx).append (hrk.append (by simp))
      have h1 := hmemA x hx
      by_contra hlt
      exact hA _ _ _ hs3 (by unfold Bad; omega)
    have hc1 : c = s + 2 := by
      have hcnt := hR (s + 2)
      rw [if_pos (by omega)] at hcnt
      have hm2 : s + 2 ∈ A ++ (replicate k (s + 1) ++ c :: C') :=
        count_pos_iff.mp (by omega)
      have hc := hmemC c (by simp)
      rcases mem_append.mp hm2 with h | h
      · have := hcA _ h; omega
      · rcases mem_append.mp h with h | h
        · have := eq_of_mem_replicate h; omega
        · rcases mem_cons.mp h with h | h
          · omega
          · have := hallC _ h; omega
    subst hc1
    have hCrep : (s + 2) :: C' = replicate (C'.length + 1) (s + 2) := by
      rw [eq_replicate_iff]; refine ⟨by simp, ?_⟩
      intro b hb; rcases mem_cons.mp hb with h | h
      · exact h
      · exact hallC b h
    have htb : ∀ y, [s + 2, y] <+ A → y = s + 2 := by
      intro y hy
      have hyA : y ∈ A := hy.subset (by simp)
      have h1 := hcA y hyA
      by_contra hne
      have hs3 : [s + 2, y] ++ [s + 2] <+ A ++ (replicate k (s + 1) ++ (s + 2) :: C') :=
        hy.append ((singleton_sublist.mpr (by simp)))
      exact hA _ _ _ hs3 (Or.inl ⟨rfl, by omega⟩)
    have hAt := tail_block (s + 2) A htb
    set A1 := A.filter (· ≠ s + 2) with hA1
    set t := A.count (s + 2) with ht
    have hcnt := hR (s + 2)
    rw [if_pos (by omega), count_append, count_append, count_rep, if_neg (by omega),
      hCrep, count_rep, if_pos rfl] at hcnt
    refine ⟨C'.length, by omega, A1, ⟨fun i => ?_, hA.sub ?_⟩, ?_⟩
    · by_cases hi : i = s + 2
      · subst hi
        rw [if_neg (by omega)]
        exact count_eq_zero.mpr (by simp [hA1, mem_filter])
      · have hci : A1.count i = A.count i := count_filter (by simp [hi])
        rw [hci]
        have := hR i
        rw [count_append, count_append, count_rep, hCrep, count_rep, if_neg hi] at this
        by_cases hi1 : i = s + 1
        · subst hi1; rw [count_eq_zero.mpr hmA, if_neg (by omega)]
        · rw [if_neg hi1] at this; split_ifs at this ⊢ <;> omega
    · exact (filter_sublist).trans (sublist_append_left _ _)
    · conv_lhs => rw [hAt, hCrep]
      have : t = k - 1 - C'.length := by omega
      simp only [suf, this, append_assoc]


lemma T_zero (k s : ℕ) : T k s 0 = {[]} := by
  ext w
  simp only [T, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hR, -⟩
    rcases w with _ | ⟨x, w⟩
    · rfl
    · have := hR.mem (mem_cons_self (a := x) (l := w)); omega
  · rintro rfl
    exact ⟨fun i => by simp, fun x y z h => by simp at h⟩

lemma T_one (k s : ℕ) : T k s 1 = {replicate k (s + 1)} := by
  ext w
  simp only [T, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hR, -⟩
    have hall : ∀ b ∈ w, b = s + 1 := fun b hb => by have := hR.mem hb; omega
    rw [eq_replicate_iff]
    refine ⟨?_, hall⟩
    rw [← count_eq_length.mpr (fun b hb => (hall b hb).symm), hR, if_pos (by omega)]
  · rintro rfl
    exact ⟨fun i => by rw [count_rep]; split_ifs <;> omega, av_replicate _ _⟩

lemma T_succ_succ {k : ℕ} (hk : 1 ≤ k) (s n : ℕ) : T k s (n + 2) =
    (fun u => u ++ replicate k (s + 1)) '' T k (s + 1) (n + 1) ∪
      (fun p : ℕ × List ℕ => p.2 ++ suf k (s + 1) p.1) '' (Set.Iio k ×ˢ T k (s + 2) n) := by
  ext w
  constructor
  · intro hw
    rcases decomp hk hw with ⟨u, hu, rfl⟩ | ⟨j, hj, u, hu, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨(j, u), ⟨hj, hu⟩, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨⟨j, u⟩, ⟨hj, hu⟩, rfl⟩)
    · exact build1 hu
    · exact build2 hj hu

lemma suf_len (k m j : ℕ) (hj : j < k) : (suf k m j).length = 2 * k := by
  simp [suf]; omega

lemma take_suf (k m j : ℕ) (hj : j < k) :
    (suf k m j).take k = replicate (k - 1 - j) (m + 1) ++ replicate (j + 1) m := by
  unfold suf
  rw [append_assoc, take_append, take_append]
  simp only [length_replicate, take_replicate]
  rw [show min k (k - 1 - j) = k - 1 - j by omega, show min (k - (k - 1 - j)) k = j + 1 by omega,
    show k - (k - 1 - j) - k = 0 by omega, Nat.zero_min, replicate_zero, append_nil]

lemma suf_inj (k m j j' : ℕ) (hj : j < k) (hj' : j' < k) (h : suf k m j = suf k m j') :
    j = j' := by
  have := congrArg (fun l => (l.take k).count m) h
  simp only [take_suf k m _ hj, take_suf k m _ hj', count_append, count_rep,
    if_neg (show m ≠ m + 1 by omega)] at this
  simp at this
  omega

lemma T_finite {k : ℕ} (hk : 1 ≤ k) : ∀ n s, (T k s n).Finite
  | 0, s => by rw [T_zero]; exact Set.finite_singleton _
  | 1, s => by rw [T_one]; exact Set.finite_singleton _
  | n + 2, s => by
    rw [T_succ_succ hk]
    exact ((T_finite hk (n + 1) (s + 1)).image _).union
      (((Set.finite_Iio k).prod (T_finite hk n (s + 2))).image _)

lemma T_ncard {k : ℕ} (hk : 1 ≤ k) : ∀ n s, (T k s n).ncard = a k n
  | 0, s => by rw [T_zero]; simp [a]
  | 1, s => by rw [T_one]; simp [a]
  | n + 2, s => by
    have hdisj : Disjoint ((fun u => u ++ replicate k (s + 1)) '' T k (s + 1) (n + 1))
        ((fun p : ℕ × List ℕ => p.2 ++ suf k (s + 1) p.1) '' (Set.Iio k ×ˢ T k (s + 2) n)) := by
      rw [Set.disjoint_left]
      rintro w ⟨u, -, rfl⟩ ⟨⟨j, u'⟩, ⟨hj, -⟩, he⟩
      have := congrArg getLast? he
      simp only [suf, getLast?_append, getLast?_replicate] at this
      simp at this
      split_ifs at this <;> simp_all <;> omega
    have hinj : Set.InjOn (fun p : ℕ × List ℕ => p.2 ++ suf k (s + 1) p.1)
        (Set.Iio k ×ˢ T k (s + 2) n) := by
      rintro ⟨j, u⟩ ⟨hj, hu⟩ ⟨j', u'⟩ ⟨hj', hu'⟩ he
      simp only [Set.mem_Iio] at he hj hj'
      have hl := congrArg length he
      simp only [length_append, suf_len k _ _ hj, suf_len k _ _ hj'] at hl
      obtain ⟨h1, h2⟩ := append_inj he (by omega)
      rw [h1, suf_inj k _ _ _ hj hj' h2]
    have hIio : (Set.Iio k).ncard = k := by
      rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    rw [T_succ_succ hk, Set.ncard_union_eq hdisj ((T_finite hk _ _).image _)
      (((Set.finite_Iio k).prod (T_finite hk n (s + 2))).image _),
      Set.ncard_image_of_injective _ (append_left_injective _),
      hinj.ncard_image, Set.ncard_prod, T_ncard hk, T_ncard hk, hIio, a]

theorem main_proof : ∀ k n : ℕ, 1 ≤ k →
    Set.ncard {w : List ℕ | OMA.S_arxiv_2312_16052_c2.IsRegular k n w ∧ Avoids w} = a k n := by
  intro k n hk
  have : {w : List ℕ | IsRegular k n w ∧ Avoids w} = T k 0 n := by
    ext w
    simp only [Set.mem_setOf_eq, T, OMA.S_arxiv_2312_16052_c2.IsRegular, avoids_iff]
    unfold R
    have : ∀ i : ℕ, (1 ≤ i ∧ i ≤ n) ↔ (0 < i ∧ i ≤ 0 + n) := fun i => by omega
    simp only [this]
  rw [this, T_ncard hk]

end Par

/-! Parts (ii) and (iii). -/

namespace New

/-- The letter `s` occurs `c` times, the letters s+1, …, s+n occur `k` times each. -/
def Reg (c k s n : ℕ) (w : List ℕ) : Prop :=
  ∀ i : ℕ, w.count i = if i = s then c else if s < i ∧ i ≤ s + n then k else 0

lemma Reg.mem {c k s n : ℕ} {w : List ℕ} (h : Reg c k s n w) {x : ℕ} (hx : x ∈ w) :
    s ≤ x ∧ x ≤ s + n := by
  have := h x
  have hp : 0 < w.count x := count_pos_iff.mpr hx
  split_ifs at this <;> omega

lemma reg_zero_succ (k s n : ℕ) (w : List ℕ) : Reg 0 k s (n + 1) w ↔ Reg k k (s + 1) n w := by
  unfold Reg
  refine forall_congr' fun i => ?_
  have : (if i = s then 0 else if s < i ∧ i ≤ s + (n + 1) then k else 0) =
      (if i = s + 1 then k else if s + 1 < i ∧ i ≤ s + 1 + n then k else 0) := by
    split_ifs <;> omega
  rw [this]

lemma count_rep (i n a : ℕ) : (replicate n a).count i = if i = a then n else 0 := by
  rw [count_replicate]
  by_cases h : i = a
  · simp [h]
  · simp [h, Ne.symm h]

lemma reg_base (c k s : ℕ) (w : List ℕ) : Reg c k s 0 w ↔ w = replicate c s := by
  constructor
  · intro hR
    have hall : ∀ b ∈ w, b = s := fun b hb => by have := hR.mem hb; omega
    rw [eq_replicate_iff]
    refine ⟨?_, hall⟩
    rw [← count_eq_length.mpr (fun b hb => (hall b hb).symm), hR, if_pos rfl]
  · rintro rfl i
    rw [count_rep]; split_ifs <;> omega

/-- The count profile of a tail: `c` copies of `s`, `j` copies of `s + 1`. -/
def TailSpec (c j s : ℕ) (t : List ℕ) : Prop :=
  ∀ i : ℕ, t.count i = if i = s then c else if i = s + 1 then j else 0

lemma reg_strip {c k s n j : ℕ} {A t : List ℕ} (hj : j ≤ k)
    (h : Reg c k s (n + 1) (A ++ t)) (ht : TailSpec c j s t) :
    Reg (k - j) k (s + 1) n A := by
  intro i
  have h1 := h i
  have h2 := ht i
  rw [count_append] at h1
  split_ifs at h1 h2 ⊢ <;> omega

lemma reg_build {c k s n j : ℕ} {A t : List ℕ} (hj : j ≤ k)
    (hA : Reg (k - j) k (s + 1) n A) (ht : TailSpec c j s t) :
    Reg c k s (n + 1) (A ++ t) := by
  intro i
  have h1 := hA i
  have h2 := ht i
  rw [count_append]
  split_ifs at h1 h2 ⊢ <;> omega

lemma tail_spec {c j s : ℕ} {B : List ℕ} (hB : ∀ y ∈ B, y = s ∨ y = s + 1)
    (hc : B.count s + 1 = c) (hj : B.count (s + 1) = j) : TailSpec c j s (s :: B) := by
  intro i
  by_cases h1 : i = s
  · subst h1; simp [hc]
  · by_cases h2 : i = s + 1
    · subst h2; simp [hj]
    · rw [if_neg h1, if_neg h2, count_eq_zero]
      intro hi
      rcases mem_cons.mp hi with h | h
      · exact h1 h
      · rcases hB i h with h | h
        · exact h1 h
        · exact h2 h

lemma split_first (m : ℕ) : ∀ w : List ℕ, m ∈ w → ∃ A B, w = A ++ m :: B ∧ m ∉ A
  | [], h => by simp at h
  | a :: w, h => by
    by_cases ha : a = m
    · exact ⟨[], w, by simp [ha], by simp⟩
    · have : m ∈ w := by
        rcases mem_cons.mp h with h | h
        · exact absurd h.symm ha
        · exact h
      obtain ⟨A, B, rfl, hA⟩ := split_first m w this
      exact ⟨a :: A, B, by simp, by simp [hA, Ne.symm ha]⟩

lemma app_inj (m : ℕ) : ∀ (A A' B B' : List ℕ), m ∉ A → m ∉ A' →
    A ++ m :: B = A' ++ m :: B' → A = A' ∧ B = B'
  | [], [], B, B', _, _, h => by simpa using h
  | [], x :: A', B, B', _, h', h => by simp_all
  | x :: A, [], B, B', h', _, h => by simp_all
  | x :: A, y :: A', B, B', h1, h2, h => by
    simp only [cons_append, cons.injEq] at h
    simp only [mem_cons, not_or] at h1 h2
    obtain ⟨rfl, h⟩ := h
    have := app_inj m A A' B B' h1.2 h2.2 h
    simp [this.1, this.2]

/-- Splitting a word at the first occurrence of its least letter. -/
lemma pre {c k s n : ℕ} {w : List ℕ} (hc : 1 ≤ c) (h : Reg c k s n w) :
    ∃ A B, w = A ++ s :: B ∧ s ∉ A ∧ ∀ x ∈ A, s < x := by
  have hs : s ∈ w := by
    rw [← count_pos_iff, h s, if_pos rfl]; omega
  obtain ⟨A, B, rfl, hA⟩ := split_first s w hs
  refine ⟨A, B, rfl, hA, fun x hx => ?_⟩
  have := h.mem (mem_append_left _ hx)
  have : x ≠ s := fun e => hA (e ▸ hx)
  omega

lemma tail_of_reg {c k s n : ℕ} {A B : List ℕ} (h : Reg c k s (n + 1) (A ++ s :: B))
    (hA : s ∉ A) (hB : ∀ y ∈ B, y = s ∨ y = s + 1) :
    TailSpec c (B.count (s + 1)) s (s :: B) ∧ B.count (s + 1) ≤ k := by
  have h1 := h s
  have h2 := h (s + 1)
  rw [count_append, count_eq_zero.mpr hA] at h1
  rw [count_append] at h2
  simp at h1 h2
  exact ⟨tail_spec hB h1 rfl, by omega⟩

lemma pair_sublist {x y : ℕ} {l : List ℕ} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    [x, y] <+ l ∨ [y, x] <+ l := by
  obtain ⟨u, v, rfl⟩ := append_of_mem hx
  rcases mem_append.mp hy with h | h
  · right
    exact (singleton_sublist.mpr h).append (cons_sublist_cons.mpr (nil_sublist v))
  · rcases mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · left
      exact (cons_sublist_cons.mpr (singleton_sublist.mpr h)).trans (sublist_append_right u _)

/-- Avoidance of a family of three-letter shapes as subsequences. -/
def Av (Bad : ℕ → ℕ → ℕ → Prop) (w : List ℕ) : Prop :=
  ∀ x y z : ℕ, [x, y, z] <+ w → ¬ Bad x y z

lemma Av.sub {Bad : ℕ → ℕ → ℕ → Prop} {u w : List ℕ} (h : Av Bad w) (hs : u <+ w) :
    Av Bad u :=
  fun x y z hx => h x y z (hx.trans hs)

lemma av_append {Bad : ℕ → ℕ → ℕ → Prop} (hB : ∀ x y z, Bad x y z → x < z)
    {u v : List ℕ} (hu : Av Bad u) (hv : Av Bad v)
    (hle : ∀ x ∈ u, ∀ y ∈ v, y ≤ x) : Av Bad (u ++ v) := by
  intro x y z hs hb
  obtain ⟨l₁, l₂, he, h1, h2⟩ := sublist_append_iff.mp hs
  rcases l₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, l₁⟩⟩⟩
  · simp at he; subst he; exact hv _ _ _ h2 hb
  · simp at he
    obtain ⟨rfl, rfl⟩ := he
    have := hle x (h1.subset (by simp)) z (h2.subset (by simp))
    have := hB _ _ _ hb; omega
  · simp at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have := hle x (h1.subset (by simp)) z (h2.subset (by simp))
    have := hB _ _ _ hb; omega
  · simp at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    exact hu _ _ _ (by simpa using h1) hb

/-- Gluing a head and a tail at a marked letter `s`. -/
def glue (s : ℕ) (p : List ℕ × List ℕ) : List ℕ := p.1 ++ s :: p.2

lemma glue_injOn (s : ℕ) : Set.InjOn (glue s) {p | s ∉ p.1} := by
  rintro ⟨A, B⟩ h ⟨A', B'⟩ h' e
  obtain ⟨rfl, rfl⟩ := app_inj s A A' B B' h h' e
  rfl

lemma card3 (s : ℕ) {S0 S1 S2 E0 E1 E2 : Set (List ℕ)}
    (f0 : S0.Finite) (f1 : S1.Finite) (f2 : S2.Finite)
    (g0 : E0.Finite) (g1 : E1.Finite) (g2 : E2.Finite)
    (n0 : ∀ A ∈ S0, s ∉ A) (n1 : ∀ A ∈ S1, s ∉ A) (n2 : ∀ A ∈ S2, s ∉ A)
    (c0 : ∀ B ∈ E0, B.count (s + 1) = 0) (c1 : ∀ B ∈ E1, B.count (s + 1) = 1)
    (c2 : ∀ B ∈ E2, B.count (s + 1) = 2) :
    (glue s '' (S0 ×ˢ E0 ∪ S1 ×ˢ E1 ∪ S2 ×ˢ E2)).Finite ∧
    (glue s '' (S0 ×ˢ E0 ∪ S1 ×ˢ E1 ∪ S2 ×ˢ E2)).ncard =
      S0.ncard * E0.ncard + S1.ncard * E1.ncard + S2.ncard * E2.ncard := by
  have hf : (S0 ×ˢ E0 ∪ S1 ×ˢ E1 ∪ S2 ×ˢ E2).Finite :=
    ((f0.prod g0).union (f1.prod g1)).union (f2.prod g2)
  refine ⟨hf.image _, ?_⟩
  have hsub : (S0 ×ˢ E0 ∪ S1 ×ˢ E1 ∪ S2 ×ˢ E2) ⊆ {p | s ∉ p.1} := by
    rintro ⟨A, B⟩ ((⟨hA, -⟩ | ⟨hA, -⟩) | ⟨hA, -⟩)
    · exact n0 A hA
    · exact n1 A hA
    · exact n2 A hA
  rw [((glue_injOn s).mono hsub).ncard_image]
  have d1 : Disjoint (S0 ×ˢ E0) (S1 ×ˢ E1) := by
    rw [Set.disjoint_left]
    rintro ⟨A, B⟩ ⟨-, hB⟩ ⟨-, hB'⟩
    have := c0 B hB; have := c1 B hB'; omega
  have d2 : Disjoint (S0 ×ˢ E0 ∪ S1 ×ˢ E1) (S2 ×ˢ E2) := by
    rw [Set.disjoint_left]
    rintro ⟨A, B⟩ (⟨-, hB⟩ | ⟨-, hB⟩) ⟨-, hB'⟩
    · have := c0 B hB; have := c2 B hB'; omega
    · have := c1 B hB; have := c2 B hB'; omega
  rw [Set.ncard_union_eq d2 ((f0.prod g0).union (f1.prod g1)) (f2.prod g2),
    Set.ncard_union_eq d1 (f0.prod g0) (f1.prod g1), Set.ncard_prod, Set.ncard_prod,
    Set.ncard_prod]

/-- Tails over the two letters s, s+1 with prescribed counts. -/
def E (c s j : ℕ) : Set (List ℕ) :=
  {B | (∀ y ∈ B, y = s ∨ y = s + 1) ∧ B.count s + 1 = c ∧ B.count (s + 1) = j}

lemma two_len {s : ℕ} : ∀ {B : List ℕ}, (∀ y ∈ B, y = s ∨ y = s + 1) →
    B.length = B.count s + B.count (s + 1)
  | [], _ => by simp
  | x :: B, h => by
    have ih := two_len (B := B) (fun y hy => h y (mem_cons_of_mem _ hy))
    rcases h x mem_cons_self with rfl | rfl
    · simp [count_cons]; omega
    · simp [count_cons]; omega

end New

namespace New

def Bad3 (x y z : ℕ) : Prop := (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z)

def Bad2 (x y z : ℕ) : Prop := (x < y ∧ y = z) ∨ (y < x ∧ x < z)

lemma bad3_lt : ∀ x y z, Bad3 x y z → x < z := by
  intro x y z h; unfold Bad3 at h; omega

lemma bad2_lt : ∀ x y z, Bad2 x y z → x < z := by
  intro x y z h; unfold Bad2 at h; omega

/-- No three consecutive letters x y x with x < y. -/
def V (w : List ℕ) : Prop := ¬ ∃ a b : ℕ, a < b ∧ [a, b, a] <:+: w

lemma V_cons3 (x y z : ℕ) (r : List ℕ) :
    V (x :: y :: z :: r) ↔ ¬ (x = z ∧ x < y) ∧ V (y :: z :: r) := by
  unfold V
  constructor
  · intro h
    refine ⟨fun ⟨h1, h2⟩ => h ⟨x, y, h2, ?_⟩, fun ⟨a, b, hab, hi⟩ => h ⟨a, b, hab, ?_⟩⟩
    · subst h1; exact (prefix_append [x, y, x] r).isInfix
    · exact hi.trans (suffix_cons x _).isInfix
  · rintro ⟨h1, h2⟩ ⟨a, b, hab, hi⟩
    rcases infix_cons_iff.mp hi with hp | hi
    · simp at hp
      exact h1 ⟨by omega, by omega⟩
    · exact h2 ⟨a, b, hab, hi⟩

lemma V_of_len {w : List ℕ} (h : w.length < 3) : V w := by
  rintro ⟨a, b, -, hi⟩
  have := hi.length_le
  simp at this; omega

lemma V.tail {x : ℕ} {l : List ℕ} (h : V (x :: l)) : V l :=
  fun ⟨a, b, hab, hi⟩ => h ⟨a, b, hab, hi.trans (suffix_cons x l).isInfix⟩

lemma V.pre {A t : List ℕ} (h : V (A ++ t)) : V A :=
  fun ⟨a, b, hab, hi⟩ => h ⟨a, b, hab, hi.trans (prefix_append A t).isInfix⟩

lemma V.suf {A t : List ℕ} (h : V (A ++ t)) : V t :=
  fun ⟨a, b, hab, hi⟩ => h ⟨a, b, hab, hi.trans (suffix_append A t).isInfix⟩

lemma V_glue {s : ℕ} {B : List ℕ} (hB : V (s :: B)) :
    ∀ {A : List ℕ}, V A → (∀ x ∈ A, s < x) → V (A ++ s :: B)
  | [], _, _ => by simpa using hB
  | [x], _, hx => by
    rcases B with _ | ⟨y, B⟩
    · exact V_of_len (by simp)
    · have := hx x (by simp)
      show V (x :: s :: y :: B)
      rw [V_cons3]; exact ⟨by omega, hB⟩
  | x :: y :: A, hA, hx => by
    have ih := V_glue hB (A := y :: A) hA.tail (fun z hz => hx z (mem_cons_of_mem _ hz))
    rcases A with _ | ⟨z, A⟩
    · show V (x :: y :: s :: B)
      rw [V_cons3]; refine ⟨?_, ih⟩
      have := hx x (by simp); omega
    · show V (x :: y :: z :: (A ++ s :: B))
      rw [V_cons3]; exact ⟨((V_cons3 x y z A).mp hA).1, ih⟩

lemma av3_two {s : ℕ} {t : List ℕ} (h : ∀ y ∈ t, y = s ∨ y = s + 1) : Av Bad3 t := by
  intro x y z hs hb
  have hx := h x (hs.subset (by simp))
  have hy := h y (hs.subset (by simp))
  have hz := h z (hs.subset (by simp))
  unfold Bad3 at hb; omega

/-- Words with `c` copies of `s` and two copies of s+1, …, s+n avoiding the
consecutive 121 and the classical 123, 132, 213. -/
def T3 (c s n : ℕ) : Set (List ℕ) := {w | Reg c 2 s n w ∧ Av Bad3 w ∧ V w}

def E3 (c s j : ℕ) : Set (List ℕ) := {B | B ∈ E c s j ∧ V (s :: B)}

lemma T3_succ {c : ℕ} (hc : 1 ≤ c) (s n : ℕ) : T3 c s (n + 1) =
    glue s '' (T3 2 (s + 1) n ×ˢ E3 c s 0 ∪ T3 1 (s + 1) n ×ˢ E3 c s 1 ∪
      T3 0 (s + 1) n ×ˢ E3 c s 2) := by
  ext w
  constructor
  · rintro ⟨hR, hAv, hV⟩
    obtain ⟨A, B, rfl, hsA, hA⟩ := pre hc hR
    have hB : ∀ y ∈ B, y = s ∨ y = s + 1 := by
      intro y hy
      by_contra hcon
      have hyw := hR.mem (mem_append_right A (mem_cons_of_mem s hy))
      have hy2 : s + 1 < y := by omega
      by_cases h1 : s + 1 ∈ A
      · exact hAv (s + 1) s y ((singleton_sublist.mpr h1).append
          (cons_sublist_cons.mpr (singleton_sublist.mpr hy)))
          (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · have h2 : s + 1 ∈ B := by
          have := hR (s + 1)
          rw [if_neg (by omega), if_pos (by omega)] at this
          have hm : s + 1 ∈ A ++ s :: B := count_pos_iff.mp (by omega)
          rcases mem_append.mp hm with h | h
          · exact absurd h h1
          · rcases mem_cons.mp h with h | h
            · omega
            · exact h
        rcases pair_sublist h2 hy (by omega) with h | h
        · exact hAv s (s + 1) y ((cons_sublist_cons.mpr h).trans (sublist_append_right A _))
            (Or.inl ⟨by omega, by omega⟩)
        · exact hAv s y (s + 1) ((cons_sublist_cons.mpr h).trans (sublist_append_right A _))
            (Or.inr (Or.inl ⟨by omega, by omega⟩))
    obtain ⟨hts, hj⟩ := tail_of_reg hR hsA hB
    have hRA := reg_strip hj hR hts
    have hAvA : Av Bad3 A := hAv.sub (sublist_append_left A _)
    have hVA : V A := hV.pre
    have hcB : B.count s + 1 = c := by have := hts s; simpa using this
    have hE : B ∈ E3 c s (B.count (s + 1)) := ⟨⟨hB, hcB, rfl⟩, hV.suf⟩
    refine ⟨(A, B), ?_, rfl⟩
    generalize B.count (s + 1) = j at hj hRA hE
    interval_cases j
    · exact Or.inl (Or.inl ⟨⟨hRA, hAvA, hVA⟩, hE⟩)
    · exact Or.inl (Or.inr ⟨⟨hRA, hAvA, hVA⟩, hE⟩)
    · exact Or.inr ⟨⟨hRA, hAvA, hVA⟩, hE⟩
  · rintro ⟨⟨A, B⟩, hmem, rfl⟩
    have key : ∀ j, j ≤ 2 → A ∈ T3 (2 - j) (s + 1) n → B ∈ E3 c s j →
        glue s (A, B) ∈ T3 c s (n + 1) := by
      rintro j hj ⟨hRA, hAvA, hVA⟩ ⟨⟨hB, hcB, hjB⟩, hVB⟩
      have hts := tail_spec hB hcB hjB
      have hxA : ∀ x ∈ A, s < x := fun x hx => by have := hRA.mem hx; omega
      refine ⟨reg_build hj hRA hts, av_append bad3_lt hAvA (av3_two (s := s) ?_) ?_,
        V_glue hVB hVA hxA⟩
      · intro y hy
        rcases mem_cons.mp hy with h | h
        · exact Or.inl h
        · exact hB y h
      · intro x hx y hy
        have := hxA x hx
        rcases mem_cons.mp hy with h | h
        · omega
        · rcases hB y h with h | h <;> omega
    rcases hmem with (⟨hA, hB⟩ | ⟨hA, hB⟩) | ⟨hA, hB⟩
    · exact key 0 (by omega) hA hB
    · exact key 1 (by omega) hA hB
    · exact key 2 (by omega) hA hB

lemma E3_10 (s : ℕ) : E3 1 s 0 = {[]} := by
  ext B
  simp only [E3, E, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hB, hc, hj⟩, hV⟩
    have hl := two_len hB
    exact length_eq_zero_iff.mp (by omega)
  · rintro rfl
    exact ⟨⟨by simp, by simp, by simp⟩, V_of_len (by simp)⟩

lemma E3_11 (s : ℕ) : E3 1 s 1 = {[s + 1]} := by
  ext B
  simp only [E3, E, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hB, hc, hj⟩, hV⟩
    have hl := two_len hB
    obtain ⟨x, rfl⟩ := length_eq_one_iff.mp (show B.length = 1 by omega)
    rcases hB x (by simp) with rfl | rfl
    · simp at hj
    · rfl
  · rintro rfl
    exact ⟨⟨by simp, by simp, by simp⟩, V_of_len (by simp)⟩

lemma E3_12 (s : ℕ) : E3 1 s 2 = {[s + 1, s + 1]} := by
  ext B
  simp only [E3, E, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hB, hc, hj⟩, hV⟩
    have hl := two_len hB
    obtain ⟨x, y, rfl⟩ := length_eq_two.mp (show B.length = 2 by omega)
    rcases hB x (by simp) with rfl | rfl <;> rcases hB y (by simp) with rfl | rfl <;>
      first | rfl | (simp [count_cons] at hc hj)
  · rintro rfl
    refine ⟨⟨by simp, by simp, by simp⟩, ?_⟩
    rw [V_cons3]; exact ⟨by omega, V_of_len (by simp)⟩

lemma E3_20 (s : ℕ) : E3 2 s 0 = {[s]} := by
  ext B
  simp only [E3, E, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hB, hc, hj⟩, hV⟩
    have hl := two_len hB
    obtain ⟨x, rfl⟩ := length_eq_one_iff.mp (show B.length = 1 by omega)
    rcases hB x (by simp) with rfl | rfl
    · rfl
    · simp at hj
  · rintro rfl
    exact ⟨⟨by simp, by simp, by simp⟩, V_of_len (by simp)⟩

lemma E3_21 (s : ℕ) : E3 2 s 1 = {[s, s + 1]} := by
  ext B
  simp only [E3, E, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hB, hc, hj⟩, hV⟩
    have hl := two_len hB
    obtain ⟨x, y, rfl⟩ := length_eq_two.mp (show B.length = 2 by omega)
    rcases hB x (by simp) with rfl | rfl <;> rcases hB y (by simp) with rfl | rfl <;>
      first | rfl | (simp [count_cons] at hc hj; done) | (simp [V_cons3] at hV)
  · rintro rfl
    refine ⟨⟨by simp, by simp, by simp⟩, ?_⟩
    rw [V_cons3]; exact ⟨by omega, V_of_len (by simp)⟩

lemma E3_22 (s : ℕ) : E3 2 s 2 = {[s, s + 1, s + 1], [s + 1, s + 1, s]} := by
  ext B
  simp only [E3, E, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨⟨hB, hc, hj⟩, hV⟩
    have hl := two_len hB
    obtain ⟨x, y, z, rfl⟩ := length_eq_three.mp (show B.length = 3 by omega)
    rcases hB x (by simp) with rfl | rfl <;> rcases hB y (by simp) with rfl | rfl <;>
      rcases hB z (by simp) with rfl | rfl <;>
      first | (left; rfl) | (right; rfl) | (simp [count_cons] at hc hj; done) |
        (simp [V_cons3] at hV)
  · rintro (rfl | rfl)
    · refine ⟨⟨by simp, by simp, by simp⟩, ?_⟩
      rw [V_cons3, V_cons3]; exact ⟨by omega, by omega, V_of_len (by simp)⟩
    · refine ⟨⟨by simp, by simp, by simp⟩, ?_⟩
      rw [V_cons3, V_cons3]; exact ⟨by omega, by omega, V_of_len (by simp)⟩

lemma T3_base {c : ℕ} (hc : c ≤ 2) (s : ℕ) : T3 c s 0 = {replicate c s} := by
  ext w
  simp only [T3, Set.mem_setOf_eq, Set.mem_singleton_iff, reg_base]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, av3_two (s := s) (fun y hy => Or.inl (eq_of_mem_replicate hy)),
      V_of_len (by simp; omega)⟩

lemma T3_zero_succ (s n : ℕ) : T3 0 s (n + 1) = T3 2 (s + 1) n := by
  ext w
  simp only [T3, Set.mem_setOf_eq, reg_zero_succ]

lemma T3_card : ∀ n s : ℕ,
    ((T3 0 s n).Finite ∧ (T3 1 s n).Finite ∧ (T3 2 s n).Finite) ∧
    (T3 0 s n).ncard = a 1 n ^ 2 ∧ (T3 2 s n).ncard = a 1 (n + 1) ^ 2 ∧
    (T3 1 s n).ncard + a 1 n ^ 2 = 2 * a 1 n * a 1 (n + 1)
  | 0, s => by
    rw [T3_base (by omega), T3_base (by omega), T3_base (by omega)]
    simp [a]
  | n + 1, s => by
    obtain ⟨⟨f0, f1, f2⟩, e0, e2, e1⟩ := T3_card n (s + 1)
    have hn : ∀ c, ∀ A ∈ T3 c (s + 1) n, s ∉ A := fun c A hA hs => by
      have := hA.1.mem hs; omega
    have k1 := card3 s f2 f1 f0 (Set.finite_singleton ([] : List ℕ))
      (Set.finite_singleton [s + 1]) (Set.finite_singleton [s + 1, s + 1])
      (hn 2) (hn 1) (hn 0) (by simp) (by simp) (by simp)
    have k2 := card3 s f2 f1 f0 (Set.finite_singleton [s])
      (Set.finite_singleton [s, s + 1])
      (Set.toFinite {[s, s + 1, s + 1], [s + 1, s + 1, s]})
      (hn 2) (hn 1) (hn 0) (by simp) (by simp) (by simp)
    have hp : ({[s, s + 1, s + 1], [s + 1, s + 1, s]} : Set (List ℕ)).ncard = 2 :=
      Set.ncard_pair (by simp)
    rw [T3_zero_succ, T3_succ (le_refl 1), T3_succ (by omega : 1 ≤ 2), E3_10, E3_11, E3_12,
      E3_20, E3_21, E3_22]
    simp only [Set.ncard_singleton, hp, mul_one] at k1 k2
    refine ⟨⟨f2, k1.1, k2.1⟩, e2, ?_, ?_⟩
    · rw [k2.2, e2, e0]
      have h2 : a 1 (n + 2) = a 1 (n + 1) + a 1 n := by simp [a]
      rw [show n + 1 + 1 = n + 2 from rfl, h2]
      nlinarith [e1]
    · rw [k1.2, e2, e0]
      have h2 : a 1 (n + 2) = a 1 (n + 1) + a 1 n := by simp [a]
      rw [show n + 1 + 1 = n + 2 from rfl, h2]
      nlinarith [e1]

end New

namespace New

lemma av2_two {s : ℕ} {t : List ℕ} (h : ∀ y ∈ t, y = s ∨ y = s + 1)
    (hc : t.count (s + 1) ≤ 1) : Av Bad2 t := by
  intro x y z hs hb
  have hx := h x (hs.subset (by simp))
  have hy := h y (hs.subset (by simp))
  have hz := h z (hs.subset (by simp))
  rcases hb with ⟨h1, rfl⟩ | h2
  · have hy' : y = s + 1 := by omega
    have hx' : x = s := by omega
    rw [hx', hy'] at hs
    have := hs.count_le (s + 1)
    simp [count_cons] at this
    omega
  · omega

/-- Words with `c` copies of `s` and `k` copies of s+1, …, s+n avoiding 122 and 213. -/
def T2 (k c s n : ℕ) : Set (List ℕ) := {w | Reg c k s n w ∧ Av Bad2 w}

lemma T2_succ {k c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (s n : ℕ) : T2 k c s (n + 1) =
    glue s '' (T2 k k (s + 1) n ×ˢ E c s 0 ∪ T2 k (k - 1) (s + 1) n ×ˢ E c s 1 ∪
      (∅ : Set (List ℕ)) ×ˢ (∅ : Set (List ℕ))) := by
  ext w
  constructor
  · rintro ⟨hR, hAv⟩
    obtain ⟨A, B, rfl, hsA, hA⟩ := pre hc hR
    have hcnt : B.count (s + 1) ≤ 1 := by
      by_contra hcon
      have h2 : replicate 2 (s + 1) <+ B := replicate_sublist_iff.mpr (by omega)
      exact hAv s (s + 1) (s + 1)
        ((cons_sublist_cons.mpr h2).trans (sublist_append_right A _)) (Or.inl ⟨by omega, rfl⟩)
    have hB : ∀ y ∈ B, y = s ∨ y = s + 1 := by
      intro y hy
      by_contra hcon
      have hyw := hR.mem (mem_append_right A (mem_cons_of_mem s hy))
      have hy2 : s + 1 < y := by omega
      have h1 : s + 1 ∈ A := by
        have := hR (s + 1)
        rw [if_neg (by omega), if_pos (by omega), count_append] at this
        simp at this
        exact count_pos_iff.mp (by omega)
      exact hAv (s + 1) s y ((singleton_sublist.mpr h1).append
          (cons_sublist_cons.mpr (singleton_sublist.mpr hy)))
          (Or.inr ⟨by omega, by omega⟩)
    obtain ⟨hts, hj⟩ := tail_of_reg hR hsA hB
    have hRA := reg_strip hj hR hts
    have hAvA : Av Bad2 A := hAv.sub (sublist_append_left A _)
    have hcB : B.count s + 1 = c := by have := hts s; simpa using this
    have hE : B ∈ E c s (B.count (s + 1)) := ⟨hB, hcB, rfl⟩
    refine ⟨(A, B), ?_, rfl⟩
    generalize B.count (s + 1) = j at hj hRA hE hcnt
    interval_cases j
    · exact Or.inl (Or.inl ⟨⟨hRA, hAvA⟩, hE⟩)
    · exact Or.inl (Or.inr ⟨⟨hRA, hAvA⟩, hE⟩)
  · rintro ⟨⟨A, B⟩, hmem, rfl⟩
    have key : ∀ j, j ≤ 1 → A ∈ T2 k (k - j) (s + 1) n → B ∈ E c s j →
        glue s (A, B) ∈ T2 k c s (n + 1) := by
      rintro j hj ⟨hRA, hAvA⟩ ⟨hB, hcB, hjB⟩
      have hts := tail_spec hB hcB hjB
      have hxA : ∀ x ∈ A, s < x := fun x hx => by have := hRA.mem hx; omega
      refine ⟨reg_build (by omega) hRA hts,
        av_append bad2_lt hAvA (av2_two (s := s) ?_ ?_) ?_⟩
      · intro y hy
        rcases mem_cons.mp hy with h | h
        · exact Or.inl h
        · exact hB y h
      · simp; omega
      · intro x hx y hy
        have := hxA x hx
        rcases mem_cons.mp hy with h | h
        · omega
        · rcases hB y h with h | h <;> omega
    rcases hmem with (⟨hA, hB⟩ | ⟨hA, hB⟩) | ⟨hA, hB⟩
    · exact key 0 (by omega) hA hB
    · exact key 1 (by omega) hA hB
    · exact absurd hA (Set.notMem_empty _)

lemma all_s {s : ℕ} {u : List ℕ} (h : ∀ y ∈ u, y = s ∨ y = s + 1)
    (h0 : u.count (s + 1) = 0) : u = replicate (u.count s) s := by
  rw [eq_replicate_iff]
  refine ⟨by have := two_len h; omega, fun y hy => ?_⟩
  rcases h y hy with h | h
  · exact h
  · exact absurd (h ▸ hy) (count_eq_zero.mp h0)

lemma E_zero {c : ℕ} (hc : 1 ≤ c) (s : ℕ) : E c s 0 = {replicate (c - 1) s} := by
  ext B
  simp only [E, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hB, hcB, hj⟩
    have := all_s hB hj
    rw [this]; congr 1; omega
  · rintro rfl
    refine ⟨fun y hy => Or.inl (eq_of_mem_replicate hy), ?_, ?_⟩
    · rw [count_rep, if_pos rfl]; omega
    · rw [count_rep, if_neg (by omega)]

/-- The tail with its single `s + 1` after `i` copies of `s`. -/
def tl (c s i : ℕ) : List ℕ := replicate i s ++ (s + 1) :: replicate (c - 1 - i) s

lemma E_one (c s : ℕ) : E c s 1 = tl c s '' Set.Iio c := by
  ext B
  simp only [E, Set.mem_setOf_eq, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨hB, hcB, hj⟩
    have hm : s + 1 ∈ B := count_pos_iff.mp (by omega)
    obtain ⟨u, v, rfl⟩ := append_of_mem hm
    rw [count_append, count_cons_self] at hj
    rw [count_append, count_cons] at hcB
    simp at hcB
    have hu := all_s (u := u) (fun y hy => hB y (mem_append_left _ hy)) (by omega)
    have hv := all_s (u := v)
      (fun y hy => hB y (mem_append_right _ (mem_cons_of_mem _ hy))) (by omega)
    refine ⟨u.count s, by omega, ?_⟩
    unfold tl
    rw [show c - 1 - u.count s = v.count s by omega, ← hu, ← hv]
  · rintro ⟨i, hi, rfl⟩
    unfold tl
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases mem_append.mp hy with h | h
      · exact Or.inl (eq_of_mem_replicate h)
      · rcases mem_cons.mp h with h | h
        · exact Or.inr h
        · exact Or.inl (eq_of_mem_replicate h)
    · rw [count_append, count_cons, count_rep, count_rep, if_pos rfl]
      simp; omega
    · rw [count_append, count_cons_self, count_rep, count_rep, if_neg (by omega)]
      simp

lemma tl_injOn (c s : ℕ) : Set.InjOn (tl c s) (Set.Iio c) := by
  intro i _ i' _ h
  unfold tl at h
  have hn : ∀ i : ℕ, s + 1 ∉ replicate i s := fun i hm => by
    have := eq_of_mem_replicate hm; omega
  have := (app_inj (s + 1) _ _ _ _ (hn i) (hn i') h).1
  simpa using congrArg length this

lemma T2_base (k c s : ℕ) : T2 k c s 0 = {replicate c s} := by
  ext w
  simp only [T2, Set.mem_setOf_eq, Set.mem_singleton_iff, reg_base]
  constructor
  · exact fun h => h.1
  · rintro rfl
    refine ⟨rfl, av2_two (s := s) (fun y hy => Or.inl (eq_of_mem_replicate hy)) ?_⟩
    rw [count_rep, if_neg (by omega)]; omega

lemma T2_zero_succ (k s n : ℕ) : T2 k 0 s (n + 1) = T2 k k (s + 1) n := by
  ext w
  simp only [T2, Set.mem_setOf_eq, reg_zero_succ]

lemma T2_step {k c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (s n : ℕ)
    (f0 : (T2 k k (s + 1) n).Finite) (f1 : (T2 k (k - 1) (s + 1) n).Finite) :
    (T2 k c s (n + 1)).Finite ∧ (T2 k c s (n + 1)).ncard =
      (T2 k k (s + 1) n).ncard + (T2 k (k - 1) (s + 1) n).ncard * c := by
  have hn : ∀ c, ∀ A ∈ T2 k c (s + 1) n, s ∉ A := fun c A hA hs => by
    have := hA.1.mem hs; omega
  have hI : (Set.Iio c).ncard = c := by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have k1 := card3 s f0 f1 Set.finite_empty (Set.finite_singleton (replicate (c - 1) s))
    ((Set.finite_Iio c).image (tl c s)) Set.finite_empty
    (hn k) (hn (k - 1)) (by simp)
    (by
      intro B hB
      rw [Set.mem_singleton_iff] at hB
      rw [hB, count_rep, if_neg (by omega)])
    (by
      intro B hB
      rw [← E_one] at hB
      exact hB.2.2)
    (by simp)
  rw [T2_succ hk hc, E_zero hc, E_one]
  refine ⟨k1.1, ?_⟩
  rw [k1.2, (tl_injOn c s).ncard_image, hI]
  simp

lemma T2_card {k : ℕ} (hk : 2 ≤ k) : ∀ n s : ℕ,
    (∀ c, (T2 k c s n).Finite) ∧
    (T2 k 0 s n).ncard = b k n ∧ (T2 k k s n).ncard = b k (n + 1) ∧
    k * (T2 k (k - 1) s n).ncard = (k - 1) * b k (n + 1) + b k n
  | 0, s => by
    simp only [T2_base, Set.ncard_singleton, Set.finite_singleton, b]
    refine ⟨fun _ => trivial, trivial, trivial, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp
  | n + 1, s => by
    obtain ⟨f, e0, ek, e1⟩ := T2_card hk n (s + 1)
    have hfin : ∀ c, (T2 k c s (n + 1)).Finite := by
      intro c
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · rw [T2_zero_succ]; exact f k
      · exact (T2_step hk hc s n (f k) (f (k - 1))).1
    refine ⟨hfin, ?_, ?_, ?_⟩
    · rw [T2_zero_succ, ek]
    · rw [(T2_step hk (by omega) s n (f k) (f (k - 1))).2, ek]
      have h2 : b k (n + 2) = k * b k (n + 1) + b k n := by simp [b]
      rw [show n + 1 + 1 = n + 2 from rfl, h2]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at e1 ⊢
      nlinarith [e1]
    · rw [(T2_step hk (by omega : 1 ≤ k - 1) s n (f k) (f (k - 1))).2, ek]
      have h2 : b k (n + 2) = k * b k (n + 1) + b k n := by simp [b]
      rw [show n + 1 + 1 = n + 2 from rfl, h2]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at e1 ⊢
      nlinarith [e1]

lemma isRegular_iff (k n : ℕ) (w : List ℕ) : IsRegular k n w ↔ Reg 0 k 0 n w := by
  unfold OMA.S_arxiv_2312_16052_c2.IsRegular Reg
  refine forall_congr' fun i => ?_
  have : (if 1 ≤ i ∧ i ≤ n then k else 0) =
      (if i = 0 then 0 else if 0 < i ∧ i ≤ 0 + n then k else 0) := by
    split_ifs <;> omega
  rw [this]

lemma avoids122_iff (w : List ℕ) : Avoids122 w ↔ Av Bad2 w := by
  unfold Avoids122 Av Bad2
  constructor
  · rintro ⟨h1, h2⟩ x y z hs hb
    rcases hb with ⟨h, rfl⟩ | ⟨h, h'⟩
    · exact h1 ⟨x, y, h, hs⟩
    · exact h2 ⟨y, x, z, h, h', hs⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, hab, hs⟩; exact h _ _ _ hs (Or.inl ⟨hab, rfl⟩)
    · rintro ⟨a, b, c, hab, hbc, hs⟩; exact h _ _ _ hs (Or.inr ⟨hab, hbc⟩)

lemma avoidsConsecutive_iff (w : List ℕ) : AvoidsConsecutive w ↔ Av Bad3 w ∧ V w := by
  unfold AvoidsConsecutive Av Bad3 V
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h1⟩
    intro x y z hs hb
    rcases hb with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h2 ⟨x, y, z, h, h', hs⟩
    · exact h3 ⟨x, z, y, h, h', hs⟩
    · exact h4 ⟨y, x, z, h, h', hs⟩
  · rintro ⟨h, hV⟩
    refine ⟨hV, ?_, ?_, ?_⟩
    · rintro ⟨a, b, c, hab, hbc, hs⟩; exact h _ _ _ hs (Or.inl ⟨hab, hbc⟩)
    · rintro ⟨a, b, c, hab, hbc, hs⟩; exact h _ _ _ hs (Or.inr (Or.inl ⟨hab, hbc⟩))
    · rintro ⟨a, b, c, hab, hbc, hs⟩; exact h _ _ _ hs (Or.inr (Or.inr ⟨hab, hbc⟩))

theorem part2 : ∀ k n : ℕ, 2 ≤ k →
    Set.ncard {w : List ℕ | IsRegular k n w ∧ Avoids122 w} = b k n := by
  intro k n hk
  have : {w : List ℕ | IsRegular k n w ∧ Avoids122 w} = T2 k 0 0 n := by
    ext w
    simp only [Set.mem_setOf_eq, T2, isRegular_iff, avoids122_iff]
  rw [this, (T2_card hk n 0).2.1]

theorem part3 : ∀ n : ℕ,
    Set.ncard {w : List ℕ | IsRegular 2 n w ∧ AvoidsConsecutive w} = a 1 n ^ 2 := by
  intro n
  have : {w : List ℕ | IsRegular 2 n w ∧ AvoidsConsecutive w} = T3 0 0 n := by
    ext w
    simp only [Set.mem_setOf_eq, T3, isRegular_iff, avoidsConsecutive_iff]
  rw [this, (T3_card n 0).2.1]

end New

end OMA.P_arxiv_2312_16052_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16052_c2.main :=
  ⟨OMA.P_arxiv_2312_16052_c2.Par.main_proof, OMA.P_arxiv_2312_16052_c2.New.part2,
    OMA.P_arxiv_2312_16052_c2.New.part3⟩
