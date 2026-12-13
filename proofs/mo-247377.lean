import OMAStatements.S_mo_247377
import Mathlib
-- Credit: @pankajarm

namespace OMA.X202W4A
open OMA.S_mo_247377

theorem fFin_eq (n x : ℕ) : fFin n x = x + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show f0^[k+1] x = x + (k+1)
    rw [Function.iterate_succ_apply']
    change f0 (fFin k x) = _
    rw [ih]; simp [f0]; omega

theorem fOmega_eq (x : ℕ) : fOmega x = 2 * x := by
  show fFin x x = _
  rw [fFin_eq]; ring

theorem fOmegaAdd_eq (n x : ℕ) : fOmegaAdd n x = 2 ^ n * x := by
  induction n with
  | zero => simp [fOmegaAdd]
  | succ k ih =>
    show fOmega^[k+1] x = _
    rw [Function.iterate_succ_apply']
    change fOmega (fOmegaAdd k x) = _
    rw [ih, fOmega_eq]; ring

theorem fOmegaTwo_eq (x : ℕ) : fOmegaTwo x = 2 ^ x * x := by
  show fOmegaAdd x x = _
  exact fOmegaAdd_eq x x

end OMA.X202W4A

open OMA.X202W4A in
theorem OMA.solution : type_of% @OMA.S_mo_247377.main := by
  refine ⟨fFin_eq, fOmega_eq, fOmegaAdd_eq, fOmegaTwo_eq, ?_, ?_, ?_, ?_⟩
  · intro n a b h
    rw [fFin_eq, fFin_eq]; omega
  · intro a b h
    rw [fOmega_eq, fOmega_eq]; omega
  · intro n a b h
    rw [fOmegaAdd_eq, fOmegaAdd_eq]
    exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  · intro a b h
    rw [fOmegaTwo_eq, fOmegaTwo_eq]
    calc 2 ^ a * a < 2 ^ a * b := Nat.mul_lt_mul_of_pos_left h (by positivity)
      _ ≤ 2 ^ b * b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h.le)
