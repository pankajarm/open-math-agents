import OMAStatements.S_arxiv_1805_09126
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09126.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h u v i hh
    simp only [OMA.S_arxiv_1805_09126.perD, OMA.S_arxiv_1805_09126.perA]
    field_simp
    ring
  · intro N h u v i hh hN hi
    simp only [OMA.S_arxiv_1805_09126.bdD, OMA.S_arxiv_1805_09126.bdA]
    split_ifs with h0 h1
    · field_simp
      ring
    · field_simp
      ring
    · field_simp
      ring
  · intro x j s c hc
    by_contra hne
    push Not at hne
    have h4 := hc 4 (by norm_num)
    have h2 := hc 2 (by norm_num)
    simp only [if_neg (show (4:ℕ) ≠ 2 by norm_num)] at h4 h2
    have hterm : ∀ k ∈ s, 0 ≤ c k * (x (j + k) - x j) ^ 4 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · exact mul_nonneg (hne k hk hk0) (by positivity)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h4
    have : ∑ k ∈ s, c k * (x (j + k) - x j) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have := hz k hk
      rcases mul_eq_zero.1 this with h | h
      · simp [h]
      · have : x (j + k) - x j = 0 := pow_eq_zero_iff (by norm_num) |>.1 h
        simp [this]
    rw [this] at h2
    norm_num at h2
