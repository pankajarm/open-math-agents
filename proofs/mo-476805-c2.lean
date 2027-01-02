import OMAStatements.S_mo_476805_c2
import Mathlib

namespace W476805
open MeasureTheory OMA.S_mo_476805_c2

lemma cut {E : Set ℝ} (hE : IsArcUnion E) (c : ℝ) : IsArcUnion (E ∩ Set.Icc 0 c) := by
  obtain ⟨s, hs, rfl⟩ := hE
  refine ⟨s.image (fun p => (max p.1 0, min p.2 c)), ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨le_max_right _ _, (min_le_left _ _).trans (hs p hp).2⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Icc, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨⟨p, hp, h1, h2⟩, h3, h4⟩
      exact ⟨_, ⟨p, hp, rfl⟩, max_le h1 h3, le_min h2 h4⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, h1, h2⟩
      exact ⟨⟨p, hp, (le_max_left _ _).trans h1, h2.trans (min_le_left _ _)⟩,
        (le_max_right _ _).trans h1, h2.trans (min_le_right _ _)⟩

lemma union {A B : Set ℝ} (hA : IsArcUnion A) (hB : IsArcUnion B) : IsArcUnion (A ∪ B) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hA
  obtain ⟨t, ht, rfl⟩ := hB
  refine ⟨s ∪ t, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact hs p h
    · exact ht p h
  · rw [Finset.set_biUnion_union]

lemma diff_sub (E : Set ℝ) (a b : ℝ) :
    symmDiff (E ∩ Set.Icc 0 a) (E ∩ Set.Icc 0 b) ⊆ Set.Ioc (min a b) (max a b) := by
  intro x hx
  rcases hx with ⟨⟨hxE, h0, ha⟩, hn⟩ | ⟨⟨hxE, h0, hb⟩, hn⟩
  · have : b < x := by
      by_contra h
      exact hn ⟨hxE, h0, not_lt.1 h⟩
    exact ⟨(min_le_right _ _).trans_lt this, ha.trans (le_max_left _ _)⟩
  · have : a < x := by
      by_contra h
      exact hn ⟨hxE, h0, not_lt.1 h⟩
    exact ⟨(min_le_left _ _).trans_lt this, hb.trans (le_max_right _ _)⟩

lemma symmDiff_union_sub (A B A' B' : Set ℝ) :
    symmDiff (A ∪ B) (A' ∪ B') ⊆ symmDiff A A' ∪ symmDiff B B' := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
  tauto

lemma len_le (E : Set ℝ) (a b : ℝ) :
    volume.real (symmDiff (E ∩ Set.Icc 0 a) (E ∩ Set.Icc 0 b)) ≤ |a - b| := by
  have hfin : volume (Set.Ioc (min a b) (max a b)) ≠ ⊤ := by simp
  refine (measureReal_mono (diff_sub E a b) hfin).trans ?_
  rw [Real.volume_real_Ioc_of_le min_le_max, max_sub_min_eq_abs']

lemma len_le' (E : Set ℝ) (a b : ℝ) :
    volume (symmDiff (E ∩ Set.Icc 0 a) (E ∩ Set.Icc 0 b)) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (measure_mono (diff_sub E a b))

end W476805

open W476805 MeasureTheory OMA.S_mo_476805_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_476805_c2.main := by
  intro E F hE hF
  have sub1 : ∀ {G : Set ℝ}, IsArcUnion G → G ⊆ Set.Icc 0 1 := by
    rintro G ⟨s, hs, rfl⟩ x hx
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hx
    obtain ⟨p, hp, h1, h2⟩ := hx
    exact ⟨(hs p hp).1.trans h1, h2.trans (hs p hp).2⟩
  refine ⟨fun t => E ∩ Set.Icc 0 (1 - 2 * t) ∪ F ∩ Set.Icc 0 (2 * t - 1), ?_, ?_, ?_, ?_⟩
  · simp only
    norm_num
    exact sub1 hE
  · simp only
    norm_num
    exact sub1 hF
  · intro t _
    exact union (cut hE _) (cut hF _)
  · intro s _ t _
    unfold flatDist
    refine (measureReal_mono (symmDiff_union_sub _ _ _ _)
      (measure_union_ne_top (len_le' E _ _) (len_le' F _ _))).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    have h1 := len_le E (1 - 2 * s) (1 - 2 * t)
    have h2 := len_le F (2 * s - 1) (2 * t - 1)
    have e1 : |1 - 2 * s - (1 - 2 * t)| = 2 * |s - t| := by
      rw [show 1 - 2 * s - (1 - 2 * t) = -(2 * (s - t)) by ring, abs_neg, abs_mul, abs_two]
    have e2 : |2 * s - 1 - (2 * t - 1)| = 2 * |s - t| := by
      rw [show 2 * s - 1 - (2 * t - 1) = 2 * (s - t) by ring, abs_mul, abs_two]
    linarith
