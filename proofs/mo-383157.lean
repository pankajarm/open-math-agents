import OMAStatements.S_mo_383157
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_383157.main := by
  refine ⟨fun n m => ?_, fun n m k => ?_⟩
  · unfold OMA.S_mo_383157.virasoroCocycle
    by_cases h : n + m = 0
    · have hm : m = -n := by omega
      rw [if_pos h, if_pos (by omega), hm]
      push_cast
      ring
    · rw [if_neg h, if_neg (by omega)]
      simp
  · unfold OMA.S_mo_383157.virasoroCocycle
    by_cases h : n + m + k = 0
    · have hk : k = -n - m := by omega
      rw [if_pos h, if_pos (by omega), if_pos (by omega), hk]
      push_cast
      ring
    · rw [if_neg h, if_neg (by omega), if_neg (by omega)]
      simp
