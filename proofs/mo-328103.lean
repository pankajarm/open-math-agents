import OMAStatements.S_mo_328103
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_328103.main := by
  intro A _ a ha
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖a ^ n‖ := fun n hn => norm_pos_iff.mpr (ha n hn)
  refine ⟨fun m n hm hn => ?_, fun n hn => ?_⟩
  · rw [← Real.log_mul (hpos m hm).ne' (hpos n hn).ne', pow_add]
    exact Real.log_le_log (hpos (m + n) (by omega) |>.trans_le (by rw [pow_add])) (norm_mul_le _ _)
  · have h1 : 0 < ‖a‖ := by simpa using hpos 1 le_rfl
    rw [← Real.log_pow]
    exact Real.log_le_log (hpos n hn) (norm_pow_le' a (by omega))
