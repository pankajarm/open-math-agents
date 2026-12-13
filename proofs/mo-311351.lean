import OMAStatements.S_mo_311351
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_311351.main := by
  intro R _ p _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pow_char, one_pow]
  · intro n
    rw [sub_pow_char_pow, one_pow]
  · intro _ n a h
    have h0 : (a - 1) ^ (p ^ n) = 0 := by rw [sub_pow_char_pow, one_pow, h, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero) |>.mp h0)
