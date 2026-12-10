import OMAStatements.S_arxiv_1810_03178
import Mathlib

namespace OMA.S_arxiv_1810_03178

open Finset

lemma card_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter (fun i => P (e i))).card = (univ.filter P).card :=
  Finset.card_equiv e (fun i => by simp)

lemma sorted_mono {n : ℕ} (x : Fin n → ℚ) : Monotone (sorted x) := Tuple.monotone_sort x

lemma card_sorted_le {n : ℕ} (x : Fin n → ℚ) (c : ℚ) :
    (univ.filter (fun i => sorted x i ≤ c)).card = (univ.filter (fun j => x j ≤ c)).card :=
  card_comp_perm (Tuple.sort x) (fun j => x j ≤ c)

lemma card_sorted_lt {n : ℕ} (x : Fin n → ℚ) (c : ℚ) :
    (univ.filter (fun i => sorted x i < c)).card = (univ.filter (fun j => x j < c)).card :=
  card_comp_perm (Tuple.sort x) (fun j => x j < c)

lemma part1 {n : ℕ} (x y : Fin n → ℚ) (h : ∀ i, x i ≤ y i) (i : Fin n) :
    sorted x i ≤ sorted y i := by
  by_contra hlt
  push Not at hlt
  have h1 : (univ.filter (fun i' => sorted x i' ≤ sorted y i)) ⊆ Finset.Iio i := by
    intro i' hi'
    simp only [mem_filter, mem_univ, true_and] at hi'
    rw [Finset.mem_Iio]
    by_contra hge
    push Not at hge
    exact absurd (lt_of_lt_of_le hlt (sorted_mono x hge)) (not_lt.2 hi')
  have h2 : Finset.Iic i ⊆ univ.filter (fun i' => sorted y i' ≤ sorted y i) := by
    intro i' hi'
    rw [Finset.mem_Iic] at hi'
    simp only [mem_filter, mem_univ, true_and]
    exact sorted_mono y hi'
  have h3 : univ.filter (fun j => y j ≤ sorted y i) ⊆ univ.filter (fun j => x j ≤ sorted y i) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact le_trans (h j) hj
  have c1 := card_le_card h1
  have c2 := card_le_card h2
  have c3 := card_le_card h3
  rw [Fin.card_Iio] at c1
  rw [Fin.card_Iic] at c2
  rw [card_sorted_le] at c1 c2
  omega

lemma fiber {n : ℕ} (x y : Fin n → ℚ) (h : ∀ i, x i ≤ y i) (v : ℚ) :
    (univ.filter (fun i => sorted x i = sorted y i ∧ sorted x i = v)).card ≤
      (univ.filter (fun j => x j = y j ∧ x j = v)).card := by
  rcases (univ.filter (fun i => sorted x i = sorted y i ∧ sorted x i = v)).eq_empty_or_nonempty
    with hT | ⟨i0, hi0⟩
  · rw [hT]; exact Nat.zero_le _
  simp only [mem_filter, mem_univ, true_and] at hi0
  obtain ⟨he, hv⟩ := hi0
  have hBA : univ.filter (fun i => sorted x i < v) ⊆ univ.filter (fun i => sorted y i ≤ v) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have hlt : i ≤ i0 := by
      by_contra hc
      push Not at hc
      have := sorted_mono x hc.le
      linarith
    have := sorted_mono y hlt
    linarith
  have hTA : univ.filter (fun i => sorted x i = sorted y i ∧ sorted x i = v) ⊆
      univ.filter (fun i => sorted y i ≤ v) \ univ.filter (fun i => sorted x i < v) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, mem_sdiff] at hi ⊢
    constructor
    · linarith [hi.1, hi.2]
    · linarith [hi.2]
  have hU : univ.filter (fun j => y j ≤ v) \ univ.filter (fun j => x j < v) ⊆
      univ.filter (fun j => x j = y j ∧ x j = v) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_sdiff] at hj ⊢
    have := h j
    push Not at hj
    constructor <;> linarith [hj.1, hj.2]
  have c1 := card_le_card hTA
  rw [card_sdiff_of_subset hBA, card_sorted_le, card_sorted_lt] at c1
  have c2 := card_le_card hU
  have c3 := le_card_sdiff (univ.filter (fun j => x j < v)) (univ.filter (fun j => y j ≤ v))
  omega

lemma part2 {n : ℕ} (x y : Fin n → ℚ) (h : ∀ i, x i ≤ y i) :
    (univ.filter (fun i => x i < y i)).card ≤
      (univ.filter (fun i => sorted x i < sorted y i)).card := by
  have e1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => x i < y i)
  have e2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => sorted x i < sorted y i)
  have f1 : univ.filter (fun i => ¬ x i < y i) = univ.filter (fun i => x i = y i) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hi; exact le_antisymm (h i) (not_lt.1 hi)
    · intro hi; rw [hi]; exact lt_irrefl _
  have f2 : univ.filter (fun i => ¬ sorted x i < sorted y i) =
      univ.filter (fun i => sorted x i = sorted y i) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hi; exact le_antisymm (part1 x y h i) (not_lt.1 hi)
    · intro hi; rw [hi]; exact lt_irrefl _
  rw [f1] at e1
  rw [f2] at e2
  have hmaps1 : ((univ.filter (fun i => sorted x i = sorted y i) : Finset (Fin n)) :
      Set (Fin n)).MapsTo (sorted x) (univ.image x) := by
    intro i _
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨_, rfl⟩
  have hmaps2 : ((univ.filter (fun i => x i = y i) : Finset (Fin n)) :
      Set (Fin n)).MapsTo x (univ.image x) := by
    intro i _
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨_, rfl⟩
  have s1 := card_eq_sum_card_fiberwise hmaps1
  have s2 := card_eq_sum_card_fiberwise hmaps2
  simp only [filter_filter] at s1 s2
  have hle : (univ.filter (fun i => sorted x i = sorted y i)).card ≤
      (univ.filter (fun i => x i = y i)).card := by
    rw [s1, s2]
    exact sum_le_sum (fun v _ => fiber x y h v)
  simp only [card_univ, Fintype.card_fin] at e1 e2
  omega

end OMA.S_arxiv_1810_03178

open OMA.S_arxiv_1810_03178 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03178.main := by
  intro n x y h
  refine ⟨part1 x y h, part2 x y h, ?_⟩
  intro hn
  have hden : (0 : ℚ) < (n : ℚ) - 2 := by
    have : (5 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have hsum : (∑ i ∈ univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n), sorted x i) ≤
      ∑ i ∈ univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n), sorted y i :=
    sum_le_sum (fun i _ => part1 x y h i)
  refine ⟨div_le_div_of_nonneg_right hsum hden.le, ?_⟩
  intro h3
  have h3' := le_trans h3 (part2 x y h)
  have hex : ∃ i ∈ univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n),
      sorted x i < sorted y i := by
    by_contra hne
    push Not at hne
    have hsub : univ.filter (fun i => sorted x i < sorted y i) ⊆
        ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      have hnot : ¬ (0 < i.val ∧ i.val + 1 < n) := by
        intro hm
        have := hne i (by simp only [mem_filter, mem_univ, true_and]; exact hm)
        linarith
      simp only [mem_insert, mem_singleton]
      have := i.isLt
      by_cases h0 : i.val = 0
      · left; exact Fin.ext h0
      · right; apply Fin.ext; simp only; omega
    have := (card_le_card hsub).trans card_le_two
    omega
  obtain ⟨i0, hi0, hlt⟩ := hex
  have hs : (∑ i ∈ univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n), sorted x i) <
      ∑ i ∈ univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n), sorted y i :=
    sum_lt_sum (fun i _ => part1 x y h i) ⟨i0, hi0, hlt⟩
  exact div_lt_div_of_pos_right hs hden
