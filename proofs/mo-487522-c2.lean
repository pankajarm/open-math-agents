import OMAStatements.S_mo_487522_c2
import Mathlib

namespace W1_mo_487522

open OMA.S_mo_487522_c2

lemma ratint (q : ℚ) : IsIntegral ℤ (q : ℂ) ↔ ∃ k : ℤ, q = k := by
  rw [IsIntegral.ratCast_iff, IsIntegrallyClosed.isIntegral_iff]
  simp [eq_comm]

lemma part1 (j j₀ : ℚ) (h : j ≠ j₀) :
    IsIntegral ℤ (((j : ℂ) - j₀)⁻¹) ↔ ∃ n : ℤ, n ≠ 0 ∧ j₀ = j - 1 / n := by
  have hne : j - j₀ ≠ 0 := sub_ne_zero.2 h
  have e : ((j : ℂ) - j₀)⁻¹ = (((j - j₀)⁻¹ : ℚ) : ℂ) := by push_cast; rfl
  rw [e, ratint]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
      exact hne hk
    refine ⟨k, hk0, ?_⟩
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
    rw [← hk]
    field_simp
    ring
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, by simp⟩

lemma cm_int (j : ℚ) (hj : j ∈ cmRat) : ∃ c : ℤ, j = c := by
  simp only [cmRat, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨1728, by norm_num⟩
  · exact ⟨-3375, by norm_num⟩
  · exact ⟨8000, by norm_num⟩
  · exact ⟨-32768, by norm_num⟩
  · exact ⟨54000, by norm_num⟩
  · exact ⟨287496, by norm_num⟩
  · exact ⟨-884736, by norm_num⟩
  · exact ⟨-12288000, by norm_num⟩
  · exact ⟨16581375, by norm_num⟩
  · exact ⟨-884736000, by norm_num⟩
  · exact ⟨-147197952000, by norm_num⟩
  · exact ⟨-262537412640768000, by norm_num⟩

lemma part2 (j₀ : ℤ) (j : ℚ) (hj : j ∈ cmRat) (h : j ≠ j₀) :
    IsIntegral ℤ (((j : ℂ) - j₀)⁻¹) ↔ (j₀ : ℚ) = j - 1 ∨ (j₀ : ℚ) = j + 1 := by
  have h' : IsIntegral ℤ (((j : ℂ) - j₀)⁻¹) ↔ IsIntegral ℤ (((j : ℂ) - ((j₀ : ℚ) : ℂ))⁻¹) := by
    simp
  rw [h', part1 j j₀ h]
  obtain ⟨c, rfl⟩ := cm_int j hj
  constructor
  · rintro ⟨n, hn, he⟩
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have h1 : ((c - j₀ : ℤ) : ℚ) * n = 1 := by
      push_cast
      rw [he]
      field_simp
      ring
    have h2 : (c - j₀) * n = 1 := by exact_mod_cast h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h3 | h3
    · left
      have : (j₀ : ℚ) = c - 1 := by exact_mod_cast (by omega : j₀ = c - 1)
      exact this
    · right
      have : (j₀ : ℚ) = c + 1 := by exact_mod_cast (by omega : j₀ = c + 1)
      exact this
  · rintro (he | he)
    · exact ⟨1, one_ne_zero, by rw [he]; norm_num⟩
    · exact ⟨-1, by norm_num, by rw [he]; norm_num⟩

end W1_mo_487522

open W1_mo_487522 OMA.S_mo_487522_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_487522_c2.main := by
  refine ⟨part1, part2, ?_, ?_⟩
  · norm_num [cmRat]
  · intro j hj hint
    have h2 : (2 : ℚ) ∉ cmRat := by norm_num [cmRat]
    have hne : j ≠ ((2 : ℤ) : ℚ) := by
      rintro rfl; exact h2 (by simpa using hj)
    have := (part2 2 j hj hne).1 (by simpa using hint)
    simp only [cmRat, Finset.mem_insert, Finset.mem_singleton] at hj
    push_cast at this
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at this
