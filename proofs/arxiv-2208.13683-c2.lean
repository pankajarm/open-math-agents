import OMAStatements.S_arxiv_2208_13683_c2
import Mathlib

namespace W28a
open OMA.S_arxiv_2208_13683_c2
open scoped Classical

lemma nodup_of {m n : ℕ} {w : Word m n} (h : IsShuffle w) : w.Nodup := by
  rw [List.nodup_iff_sublist]
  intro a h2
  cases a with
  | inl i =>
    have := h.1.sublist (h2.filterMap Sum.getLeft?)
    simp at this
  | inr i =>
    have := h.2.sublist (h2.filterMap Sum.getRight?)
    simp at this

lemma mem_words {m n : ℕ} {w : Word m n} : w ∈ words m n ↔ IsShuffle w := by
  simp only [words, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨⟨w, nodup_of h⟩, rfl⟩, h⟩

lemma rk_indel {m n : ℕ} {u v : Word m n} (h : Indel u v) : rk v = rk u + 1 := by
  obtain ⟨hu, hv, ⟨a, b, i, rfl, rfl⟩ | ⟨a, b, i, rfl, rfl⟩⟩ := h
  · have h0 : (xs (a ++ Sum.inl i :: b)).Nodup := hu.1.imp (fun h => ne_of_lt h)
    have := h0.length_le_card
    simp [rk, xs, ys, List.filterMap_cons] at this ⊢
    omega
  · simp [rk, xs, ys, List.filterMap_cons]
    omega

lemma rk_le {m n : ℕ} {u v : Word m n} (h : Le u v) : u = v ∨ rk u < rk v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h2 ih =>
    have := rk_indel h2
    right
    rcases ih with rfl | ih <;> omega

lemma unique {m n : ℕ} {μ ν : Word m n → Word m n → ℝ} (hμ : IsMobius μ) (hν : IsMobius ν)
    {u : Word m n} (hu : u ∈ words m n) :
    ∀ k : ℕ, ∀ v ∈ words m n, rk v = k → μ u v = ν u v := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv hk
    by_cases huv : u = v
    · rw [(hμ u hu v hv).1 huv, (hν u hu v hv).1 huv]
    by_cases hl : Le u v
    · have h1 := (hμ u hu v hv).2.2 hl huv
      have h2 := (hν u hu v hv).2.2 hl huv
      have hm : v ∈ (words m n).filter (fun w => Le u w ∧ Le w v) := by
        simp only [Finset.mem_filter]
        exact ⟨hv, hl, Relation.ReflTransGen.refl⟩
      rw [← Finset.add_sum_erase _ _ hm] at h1 h2
      have h3 : ∑ w ∈ ((words m n).filter (fun w => Le u w ∧ Le w v)).erase v, μ u w
          = ∑ w ∈ ((words m n).filter (fun w => Le u w ∧ Le w v)).erase v, ν u w := by
        apply Finset.sum_congr rfl
        intro w hw
        simp only [Finset.mem_erase, Finset.mem_filter] at hw
        rcases rk_le hw.2.2.2 with h | h
        · exact absurd h hw.1
        · exact ih (rk w) (hk ▸ h) w hw.2.1 rfl
      linarith
    · rw [(hμ u hu v hv).2.1 hl, (hν u hu v hv).2.1 hl]

/-! ### The case `n = 0` -/

noncomputable def wd {m : ℕ} (A : Finset (Fin m)) : Word m 0 := (A.sort (· ≤ ·)).map Sum.inl

def st {m : ℕ} (w : Word m 0) : Finset (Fin m) := (xs w).toFinset

lemma xs_map {m n : ℕ} (l : List (Fin m)) : xs (n := n) (l.map Sum.inl) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [xs] using ih

lemma ys_map {m n : ℕ} (l : List (Fin m)) : ys (n := n) (l.map Sum.inl) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [ys] using ih

lemma eq_map {m : ℕ} (w : Word m 0) : w = (xs w).map Sum.inl := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | inl i => simpa [xs] using ih
    | inr i => exact i.elim0

lemma st_wd {m : ℕ} (A : Finset (Fin m)) : st (wd A) = A := by
  simp [st, wd, xs_map]

lemma wd_shuffle {m : ℕ} (A : Finset (Fin m)) : IsShuffle (wd A) := by
  refine ⟨?_, ?_⟩
  · rw [wd, xs_map]; exact A.sortedLT_sort.pairwise
  · rw [wd, ys_map]; exact List.Pairwise.nil

lemma sort_toFinset {m : ℕ} {l : List (Fin m)} (h : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact Finset.pairwise_sort _ _
  · exact h.imp le_of_lt
  · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (h.imp ne_of_lt)]
    simp

lemma wd_st {m : ℕ} {w : Word m 0} (h : IsShuffle w) : wd (st w) = w := by
  rw [wd, st, sort_toFinset h.1, ← eq_map]

lemma rk_wd {m : ℕ} (A : Finset (Fin m)) : rk (wd A) = m - A.card := by
  simp [rk, wd, xs_map, ys_map]

lemma sub_of_le {m : ℕ} {u v : Word m 0} (h : Le u v) : st v ⊆ st u := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ h2 ih =>
    refine Finset.Subset.trans ?_ ih
    obtain ⟨_, _, ⟨a, b, i, rfl, rfl⟩ | ⟨a, b, i, rfl, rfl⟩⟩ := h2
    · intro z; simp [st, xs]; tauto
    · exact i.elim0

lemma indel_erase {m : ℕ} (A : Finset (Fin m)) {i : Fin m} (hi : i ∈ A) :
    Indel (wd A) (wd (A.erase i)) := by
  refine ⟨wd_shuffle _, wd_shuffle _, Or.inl ?_⟩
  obtain ⟨a, b, hab⟩ := List.append_of_mem ((Finset.mem_sort (· ≤ ·)).2 hi)
  have hs := A.sortedLT_sort.pairwise
  rw [hab] at hs
  have hs' : (a ++ b).Pairwise (· < ·) := hs.sublist (by simp)
  have hA : A = (a ++ i :: b).toFinset := by rw [← hab]; simp
  have hnd := hs.imp (fun h => ne_of_lt h)
  have hE : A.erase i = (a ++ b).toFinset := by
    have h1 : i ∉ a ++ b := (List.nodup_middle.1 hnd).notMem
    ext z
    rw [hA]
    simp only [List.mem_append] at h1
    simp only [Finset.mem_erase, List.mem_toFinset, List.mem_append, List.mem_cons]
    constructor
    · tauto
    · intro hz
      refine ⟨?_, by tauto⟩
      rintro rfl
      exact h1 hz
  refine ⟨a.map Sum.inl, b.map Sum.inl, i, ?_, ?_⟩
  · rw [wd, hab]; simp
  · rw [wd, hE, sort_toFinset hs']; simp

lemma le_of_sub {m : ℕ} (B : Finset (Fin m)) : ∀ k : ℕ, ∀ A, B ⊆ A → (A \ B).card = k →
    Le (wd A) (wd B) := by
  intro k
  induction k with
  | zero =>
    intro A h hk
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
    rw [Finset.Subset.antisymm h hk]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro A h hk
    obtain ⟨i, hi⟩ : (A \ B).Nonempty := by rw [← Finset.card_pos]; omega
    have hi' := Finset.mem_sdiff.1 hi
    refine Relation.ReflTransGen.head (indel_erase A hi'.1) (ih _ ?_ ?_)
    · intro z hz
      exact Finset.mem_erase.2 ⟨fun h0 => hi'.2 (h0 ▸ hz), h hz⟩
    · have : A.erase i \ B = (A \ B).erase i := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hi, hk]; rfl

lemma le_iff {m : ℕ} (A B : Finset (Fin m)) : Le (wd A) (wd B) ↔ B ⊆ A :=
  ⟨fun h => by simpa [st_wd] using sub_of_le h, fun h => le_of_sub B _ A h rfl⟩

lemma sum_words {m : ℕ} (p : Word m 0 → Prop) [DecidablePred p] (f : Word m 0 → ℝ) :
    ∑ w ∈ (words m 0).filter p, f w = ∑ A with p (wd A), f (wd A) := by
  symm
  apply Finset.sum_bij (fun A _ => wd A)
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact ⟨mem_words.2 (wd_shuffle A), hA⟩
  · intro A _ B _ h
    rw [← st_wd A, ← st_wd B, h]
  · intro w hw
    simp only [Finset.mem_filter] at hw
    have := wd_st (mem_words.1 hw.1)
    exact ⟨st w, by simp [this, hw.2], this⟩
  · intro _ _; rfl

noncomputable def nu {m : ℕ} (u v : Word m 0) : ℝ :=
  if st v ⊆ st u then (-1) ^ (st u \ st v).card else 0

/-- Alternating sums over `B ⊆ C ⊆ A`, indexed by `A \ C`. -/
lemma sum_between {m : ℕ} {A B : Finset (Fin m)} (h : B ⊆ A) (x : ℝ) :
    ∑ C with (C ⊆ A ∧ B ⊆ C), x ^ (A \ C).card = (x + 1) ^ (A \ B).card := by
  have h1 := Finset.sum_pow_mul_eq_add_pow x 1 (A \ B)
  rw [← h1]
  apply Finset.sum_bij' (fun C _ => A \ C) (fun D _ => A \ D)
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hC ⊢
    exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hC.2
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hD ⊢
    refine ⟨Finset.sdiff_subset, fun z hz => Finset.mem_sdiff.2 ⟨h hz, fun hzD => ?_⟩⟩
    exact (Finset.mem_sdiff.1 (hD hzD)).2 hz
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    exact Finset.sdiff_sdiff_eq_self hC.1
  · intro D hD
    simp only [Finset.mem_powerset] at hD
    exact Finset.sdiff_sdiff_eq_self (hD.trans Finset.sdiff_subset)
  · intro C _
    simp

lemma sum_all {m : ℕ} (f : Word m 0 → ℝ) :
    ∑ w ∈ words m 0, f w = ∑ A, f (wd A) := by
  have := sum_words (fun _ => True) f
  simpa using this

lemma nu_mobius (m : ℕ) : IsMobius (nu (m := m)) := by
  intro u hu v hv
  have hu' := wd_st (mem_words.1 hu)
  have hv' := wd_st (mem_words.1 hv)
  generalize st u = A at hu'
  generalize st v = B at hv'
  subst hu' hv'
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h]; simp [nu]
  · intro h; rw [le_iff] at h; simp [nu, st_wd, h]
  · intro h hne
    rw [le_iff] at h
    rw [sum_words]
    simp only [le_iff]
    have hc : 0 < (A \ B).card := by
      rw [Finset.card_pos, Finset.sdiff_nonempty]
      intro h2
      exact hne (by rw [Finset.Subset.antisymm h2 h])
    have := sum_between h (-1)
    rw [neg_add_cancel, zero_pow hc.ne'] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    simp [nu, st_wd, hC.1]

lemma m_zero (m : ℕ) (q t : ℝ) : mTriangle (nu (m := m)) q t = (q * t + (1 - t)) ^ m := by
  unfold mTriangle
  rw [sum_all]
  have h1 := Finset.sum_pow_mul_eq_add_pow (1 - t) (q * t) (Finset.univ : Finset (Fin m))
  rw [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h1
  rw [add_comm (q * t), ← h1]
  apply Finset.sum_congr rfl
  intro A _
  rw [sum_words]
  simp only [le_iff]
  have h2 := sum_between (Finset.empty_subset A) (-t)
  simp only [Finset.empty_subset, and_true, Finset.sdiff_empty] at h2
  rw [show (1 - t : ℝ) = -t + 1 by ring, ← h2, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro B hB
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
  have hA : A.card ≤ m := by simpa using Finset.card_le_univ A
  have hc := Finset.card_sdiff_add_card_eq_card hB
  rw [rk_wd, rk_wd, nu, st_wd, st_wd, if_pos hB,
    show m - B.card = (m - A.card) + (A \ B).card by omega, pow_add, neg_pow t, mul_pow]
  ring

lemma case_zero (m : ℕ) : Conjecture12 m 0 := by
  refine ⟨⟨_, nu_mobius m⟩, ?_⟩
  intro μ hμ q t hq ht
  have : mTriangle μ q t = mTriangle (nu (m := m)) q t := by
    unfold mTriangle
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [unique hμ (nu_mobius m) hu _ v (Finset.mem_filter.1 hv).1 rfl]
  rw [this, m_zero]
  have h1 : q - 1 ≠ 0 := sub_ne_zero.2 hq
  have h2 : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  simp only [hTriangle, Nat.min_zero, zero_add, Finset.sum_range_one, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, mul_one, one_mul, add_zero, mul_zero, Nat.sub_zero]
  rw [← mul_pow]
  congr 1
  field_simp

/-! ### The case `m = n = 1` -/

abbrev X : Fin 1 ⊕ Fin 1 := Sum.inl 0
abbrev Y : Fin 1 ⊕ Fin 1 := Sum.inr 0

lemma words_one : words 1 1 = {[X], [], [X, Y], [Y, X], [Y]} := by
  ext w
  rw [mem_words]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have hn := nodup_of h
    have hl : w.length ≤ 2 := by simpa using hn.length_le_card
    have key : ∀ a : Fin 1 ⊕ Fin 1, a = X ∨ a = Y := by decide
    match w, hl with
    | [], _ => simp
    | [a], _ => rcases key a with rfl | rfl <;> simp
    | [a, b], _ =>
      rcases key a with rfl | rfl <;> rcases key b with rfl | rfl <;> simp at hn ⊢
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [IsShuffle, xs, ys, List.filterMap_cons]

lemma le_one {u v : Word 1 1} (hu : u ∈ words 1 1) (hv : v ∈ words 1 1) :
    Le u v ↔ u = v ∨ rk u < rk v := by
  refine ⟨rk_le, ?_⟩
  have sX : IsShuffle [X] := by simp [IsShuffle, xs, ys, List.filterMap_cons]
  have s0 : IsShuffle ([] : Word 1 1) := by simp [IsShuffle, xs, ys, List.filterMap_cons]
  have sXY : IsShuffle [X, Y] := by simp [IsShuffle, xs, ys, List.filterMap_cons]
  have sYX : IsShuffle [Y, X] := by simp [IsShuffle, xs, ys, List.filterMap_cons]
  have sY : IsShuffle [Y] := by simp [IsShuffle, xs, ys, List.filterMap_cons]
  have a1 : Indel [X] [] := ⟨sX, s0, Or.inl ⟨[], [], 0, rfl, rfl⟩⟩
  have a2 : Indel [X] [X, Y] := ⟨sX, sXY, Or.inr ⟨[X], [], 0, rfl, rfl⟩⟩
  have a3 : Indel [X] [Y, X] := ⟨sX, sYX, Or.inr ⟨[], [X], 0, rfl, rfl⟩⟩
  have b1 : Indel [] [Y] := ⟨s0, sY, Or.inr ⟨[], [], 0, rfl, rfl⟩⟩
  have b2 : Indel [X, Y] [Y] := ⟨sXY, sY, Or.inl ⟨[], [Y], 0, rfl, rfl⟩⟩
  have b3 : Indel [Y, X] [Y] := ⟨sYX, sY, Or.inl ⟨[Y], [], 0, rfl, rfl⟩⟩
  have c : Le [X] [Y] := (Relation.ReflTransGen.single a1).tail b1
  rintro (rfl | h)
  · exact Relation.ReflTransGen.refl
  rw [words_one] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact Relation.ReflTransGen.single (by assumption)
      | exact c
      | (exfalso; revert h; simp [rk, xs, ys, List.filterMap_cons])

noncomputable def nu1 (u v : Word 1 1) : ℝ :=
  if u = v then 1 else if rk u < rk v then (if rk u + 1 = rk v then -1 else 2) else 0

lemma filt (p : Word 1 1 → Prop) [DecidablePred p] (f : Word 1 1 → ℝ) :
    ∑ w ∈ (words 1 1).filter p, f w = (if p [X] then f [X] else 0) + (if p [] then f [] else 0)
      + (if p [X, Y] then f [X, Y] else 0) + (if p [Y, X] then f [Y, X] else 0)
      + (if p [Y] then f [Y] else 0) := by
  rw [Finset.sum_filter, words_one]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

lemma filt_all (f : Word 1 1 → ℝ) :
    ∑ w ∈ words 1 1, f w = f [X] + f [] + f [X, Y] + f [Y, X] + f [Y] := by
  have := filt (fun _ => True) f
  simpa using this

lemma m1 : ([X] : Word 1 1) ∈ words 1 1 := by rw [words_one]; simp
lemma m2 : ([] : Word 1 1) ∈ words 1 1 := by rw [words_one]; simp
lemma m3 : ([X, Y] : Word 1 1) ∈ words 1 1 := by rw [words_one]; simp
lemma m4 : ([Y, X] : Word 1 1) ∈ words 1 1 := by rw [words_one]; simp
lemma m5 : ([Y] : Word 1 1) ∈ words 1 1 := by rw [words_one]; simp

lemma nu1_mobius : IsMobius nu1 := by
  intro u hu v hv
  refine ⟨fun h => by simp [nu1, h], fun h => ?_, fun h hne => ?_⟩
  · rw [le_one hu hv] at h
    push Not at h
    simp [nu1, h.1, h.2]
  · rw [filt]
    simp only [le_one hu m1, le_one hu m2, le_one hu m3, le_one hu m4, le_one hu m5,
      le_one m1 hv, le_one m2 hv, le_one m3 hv, le_one m4 hv, le_one m5 hv]
    rw [le_one hu hv] at h
    rw [words_one] at hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | (exfalso; revert h; simp [rk, xs, ys, List.filterMap_cons]; done)
        | (simp [nu1, rk, xs, ys, List.filterMap_cons]; done)
        | (simp [nu1, rk, xs, ys, List.filterMap_cons]; norm_num)

lemma case_one : Conjecture12 1 1 := by
  refine ⟨⟨_, nu1_mobius⟩, ?_⟩
  intro μ hμ q t hq ht
  have : mTriangle μ q t = mTriangle nu1 q t := by
    unfold mTriangle
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [unique hμ nu1_mobius hu _ v (Finset.mem_filter.1 hv).1 rfl]
  rw [this]
  have h1 : q - 1 ≠ 0 := sub_ne_zero.2 hq
  have h2 : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  have hL : mTriangle nu1 q t = 1 - 3 * t + 2 * t ^ 2 + 3 * q * t - 3 * q * t ^ 2 + q ^ 2 * t ^ 2 := by
    unfold mTriangle
    rw [filt_all]
    simp only [filt, le_one m1 m1, le_one m1 m2, le_one m1 m3, le_one m1 m4, le_one m1 m5,
      le_one m2 m1, le_one m2 m2, le_one m2 m3, le_one m2 m4, le_one m2 m5,
      le_one m3 m1, le_one m3 m2, le_one m3 m3, le_one m3 m4, le_one m3 m5,
      le_one m4 m1, le_one m4 m2, le_one m4 m3, le_one m4 m4, le_one m4 m5,
      le_one m5 m1, le_one m5 m2, le_one m5 m3, le_one m5 m4, le_one m5 m5]
    simp [nu1, rk, xs, ys, List.filterMap_cons]
    ring
  rw [hL]
  simp only [hTriangle, min_self, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  field_simp
  ring

end W28a

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_13683_c2.main := by
  exact ⟨W28a.case_zero, W28a.case_one⟩
