import OMAStatements.S_mo_440213
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_440213.main := by
  refine ⟨?_, ?_⟩
  · intro L M _ _
    simp only [OMA.S_mo_440213.P, inv_inv]
    ring
  · rintro ⟨c, a, b, h⟩
    have h1 := h 1 1 one_ne_zero one_ne_zero
    have h2 := h 2 1 two_ne_zero one_ne_zero
    have h4 := h 4 1 (by norm_num) one_ne_zero
    simp only [OMA.S_mo_440213.Q, one_zpow, inv_one] at h1 h2 h4
    have h44 : (4 : ℝ) ^ a = (2 : ℝ) ^ a * (2 : ℝ) ^ a := by
      rw [← mul_zpow]; norm_num
    rw [h44] at h4
    have hc : c = 1 := by linarith
    subst hc
    set x := (2 : ℝ) ^ a
    norm_num at h2 h4
    nlinarith
