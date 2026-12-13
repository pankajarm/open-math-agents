import OMAStatements.S_mo_455306
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_455306

theorem x218w4_coeff_deriv (c : ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.derivative ℚ (formalLog c)) = (-c) ^ k := by
  rw [PowerSeries.coeff_derivative]
  simp only [formalLog, PowerSeries.coeff_mk]
  rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_455306.main := by
  refine ⟨fun R _ c x y z => ⟨?_, ?_, ?_, ?_, ?_⟩, fun c => ⟨x218w4_coeff_deriv c, ?_⟩⟩
  all_goals try (simp only [multFGL]; ring)
  ext n
  rw [add_mul, one_mul, map_add, x218w4_coeff_deriv, mul_assoc, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, x218w4_coeff_deriv]
    simp [pow_succ] <;> ring
