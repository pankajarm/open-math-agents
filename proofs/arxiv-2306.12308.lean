import OMAStatements.S_arxiv_2306_12308
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht htM
  set s := Real.sqrt t with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg t
  have hts : t = s ^ 2 := (Real.sq_sqrt ht).symm
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  rcases hs0.eq_or_lt with h0 | hpos
  · rw [hts, ← h0]
    norm_num
    nlinarith
  have hlogt : Real.log t = 2 * Real.log s := by
    rw [hts, Real.log_pow]; push_cast; ring
  have hlt : Real.log t ≤ 8 * M ^ 2 := by
    rw [← Real.log_exp (8 * M ^ 2)]
    exact Real.log_le_log (by rw [hts]; positivity) htM
  have hls : 2 * Real.log s ≤ 8 * M ^ 2 := by rw [← hlogt]; exact hlt
  rw [hts]
  rw [hts] at hlogt
  rw [hlogt]
  rcases le_or_gt s 4 with h4 | h4
  · have hl : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hpos
    have key : s ^ 2 * (2 * Real.log s) - s ^ 2 + 1 ≤ (s - 1) ^ 2 * (2 * s + 1) := by
      nlinarith [sq_nonneg s]
    have k2 : (s - 1) ^ 2 * (2 * s + 1) ≤ 9 * M ^ 2 * (s - 1) ^ 2 := by
      have := sq_nonneg (s - 1)
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * s + 1 ≤ 9 * M ^ 2 by nlinarith) this]
    linarith
  · have hl2 : Real.log (s / 2) ≤ s / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at hl2
    have hlog2 := Real.log_two_lt_d9
    have hl : Real.log s ≤ s / 2 - 0.3 := by norm_num at hlog2 ⊢; linarith
    have hb : (2 * s - 1) * Real.log s ≤ s * (s - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * s - 1 by linarith)]
    have key : s ^ 2 * (2 * Real.log s) - s ^ 2 + 1 ≤ (2 * Real.log s + 1) * (s - 1) ^ 2 := by
      nlinarith
    have k2 : (2 * Real.log s + 1) * (s - 1) ^ 2 ≤ 9 * M ^ 2 * (s - 1) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith
    linarith
