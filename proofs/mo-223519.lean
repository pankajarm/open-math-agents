import OMAStatements.S_mo_223519
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_223519 in
theorem OMA.solution : type_of% @OMA.S_mo_223519.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x1 x2
    simp only [aHat1, aHat2, hirzebruchL1, hirzebruchL2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  · intro p1
    simp only [aHat1, hirzebruchL1]
    ring
  · intro ph0 ph4 p1 h0 h1 h
    simp only [phStarAHat, phStarL, aHat1, hirzebruchL1, Prod.mk.injEq] at h
    have h2 : ph0 * p1 * (1 / 3 + 1 / 24) = 0 := by linarith [h.1]
    have h3 : ph0 * p1 ≠ 0 := mul_ne_zero h0 h1
    have : ph0 * p1 = 0 := by
      have := h2
      norm_num at this
      tauto
    exact h3 this
  · refine ⟨by norm_num, ?_, ?_⟩ <;> simp only [aHat1, hirzebruchL1] <;> norm_num
  · refine ⟨?_, ?_, ?_⟩
    · simp only [aHat1]; norm_num
    · simp only [phStarAHat, aHat1]; norm_num
    · intro n
      have ha : aHat1 (-48) = 2 := by simp only [aHat1]; norm_num
      rw [ha]
      refine ⟨?_, ?_⟩
      · rw [← mul_pow]; norm_num
      · positivity
