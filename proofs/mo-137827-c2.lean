import OMAStatements.S_mo_137827_c2
import Mathlib

namespace P137827
open OMA.S_mo_137827_c2

theorem den_big (s : ℚ) (h0 : 0 < s) (h1 : s < 1) (h : s ≠ 1 / 2) : 3 ≤ s.den := by
  by_contra hd
  have hpos := s.den_pos
  have hs : (s.num : ℚ) = s * s.den := (Rat.mul_den_eq_num s).symm
  have hc : s.den = 1 ∨ s.den = 2 := by omega
  rcases hc with hc | hc
  · rw [hc] at hs
    have a : (0 : ℚ) < s.num := by rw [hs]; simpa using h0
    have b : (s.num : ℚ) < 1 := by rw [hs]; simpa using h1
    have a' : 0 < s.num := by exact_mod_cast a
    have b' : s.num < 1 := by exact_mod_cast b
    omega
  · rw [hc] at hs
    have a : (0 : ℚ) < s.num := by rw [hs]; push_cast; linarith
    have b : (s.num : ℚ) < 2 := by rw [hs]; push_cast; linarith
    have a' : 0 < s.num := by exact_mod_cast a
    have b' : s.num < 2 := by exact_mod_cast b
    have c : s.num = 1 := by omega
    rw [c] at hs
    apply h; push_cast at hs; linarith

theorem low (g : ℕ) (hg : g ≤ 2) (S : Multiset ℚ) (hS : IsPolygon g S) (h0 : 0 ∉ S) : ∀ s ∈ S, s = 1 / 2 := by
  obtain ⟨hc, hb, hsym, hden⟩ := hS
  intro s hs
  by_contra hne
  have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
  have hs1 : s ≠ 1 := by
    rintro rfl
    have := hsym 1
    rw [sub_self, Multiset.count_eq_zero_of_notMem h0] at this
    exact (Multiset.count_pos.2 hs).ne this
  have hd := den_big s (lt_of_le_of_ne (hb s hs).1 hs0.symm) (lt_of_le_of_ne (hb s hs).2 hs1) hne
  have h3 : 3 ≤ S.count s := hd.trans (Nat.le_of_dvd (Multiset.count_pos.2 hs) (hden s))
  have h3' : 3 ≤ S.count (1 - s) := by rw [hsym]; exact h3
  have hdiff : s ≠ 1 - s := fun h => hne (by linarith)
  have hle : Multiset.replicate 3 s + Multiset.replicate 3 (1 - s) ≤ S := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases h1 : s = a
    · subst h1; rw [if_pos rfl, if_neg (Ne.symm hdiff)]; omega
    · by_cases h2 : 1 - s = a
      · subst h2; rw [if_neg hdiff, if_pos rfl]; omega
      · rw [if_neg h1, if_neg h2]; omega
  have := Multiset.card_le_card hle
  rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, hc] at this
  omega

def T (n : ℕ) : Multiset ℚ :=
  Multiset.replicate 3 (1 / 3) + Multiset.replicate 3 (2 / 3) + Multiset.replicate (2 * n) (1 / 2)

theorem count_T (n : ℕ) (a : ℚ) : (T n).count a =
    (if 1 / 3 = a then 3 else 0) + (if 2 / 3 = a then 3 else 0) + (if 1 / 2 = a then 2 * n else 0) := by
  simp only [T, Multiset.count_add, Multiset.count_replicate]

theorem poly_T (n : ℕ) : IsPolygon (n + 3) (T n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [T, Multiset.card_add, Multiset.card_replicate]; ring
  · intro s hs
    simp only [T, Multiset.mem_add, Multiset.mem_replicate] at hs
    rcases hs with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num
  · intro s
    rw [count_T, count_T]
    have e1 : (1 / 3 = 1 - s) = (2 / 3 = s) := propext ⟨fun h => by linarith, fun h => by linarith⟩
    have e2 : (2 / 3 = 1 - s) = (1 / 3 = s) := propext ⟨fun h => by linarith, fun h => by linarith⟩
    have e3 : (1 / 2 = 1 - s) = (1 / 2 = s) := propext ⟨fun h => by linarith, fun h => by linarith⟩
    simp only [e1, e2, e3]; ring
  · intro s
    rw [count_T]
    by_cases h1 : 1 / 3 = s
    · subst h1; norm_num
    · by_cases h2 : 2 / 3 = s
      · subst h2; norm_num
      · by_cases h3 : 1 / 2 = s
        · subst h3; norm_num
        · rw [if_neg h1, if_neg h2, if_neg h3]; simp

end P137827

theorem OMA.solution : type_of% @OMA.S_mo_137827_c2.main := by
  refine ⟨P137827.low, ?_, ?_⟩
  · intro g hg
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 3 := ⟨g - 3, by omega⟩
    refine ⟨P137827.T n, P137827.poly_T n, ?_, ?_, ?_, ?_⟩
    · rw [← Multiset.count_eq_zero, P137827.count_T]; norm_num
    · rw [P137827.count_T]; norm_num
    · rw [P137827.count_T]; norm_num
    · rw [P137827.count_T]; norm_num; omega
  · intro g S _ h h0
    have := h 0 h0
    norm_num at this
