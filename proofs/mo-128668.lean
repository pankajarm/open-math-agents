import OMAStatements.S_mo_128668
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_128668.main := by
  intro a b d p q ha hb hd hpq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · rintro ⟨k, hk, j, h1, h2⟩
      have h3 : 0 ≤ a * (k * x + d * b * j) + b * (k * y - d * a * j) := by
        have := mul_nonneg ha.le h1
        have := mul_nonneg hb.le h2
        linarith
      have h4 : a * (k * x + d * b * j) + b * (k * y - d * a * j) = k * (a * x + b * y) := by ring
      rw [h4] at h3
      by_contra hc
      push Not at hc
      have := mul_neg_of_pos_of_neg hk hc
      linarith
    · intro h
      refine ⟨d * a * b, by positivity, -(a * x), ?_, ?_⟩
      · nlinarith
      · have : d * a * b * y - d * a * -(a * x) = (d * a) * (a * x + b * y) := by ring
        rw [this]
        exact mul_nonneg (by positivity) h
  · intro x y
    exact ⟨by linear_combination x * hpq, by linear_combination y * hpq⟩
  · intro u v
    exact ⟨by linear_combination u * hpq, by linear_combination v * hpq⟩
  · constructor
    · ring
    · linear_combination d * hpq
