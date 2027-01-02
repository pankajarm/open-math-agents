import OMAStatements.S_mo_312910_c2
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

open OMA.S_mo_312910_c2

private theorem twice (a : Nat → Int) (m : Nat) :
    2 * pairing a m = a 0 ^ 2 + energy a m + a m ^ 2 := by
  induction m with
  | zero => simp [pairing, energy]; ring
  | succ i ih =>
    rw [pairing, energy, mul_sub, mul_add, ih]
    ring

private theorem nonneg (a : Nat → Int) (m : Nat) : 0 ≤ energy a m := by
  induction m with
  | zero => exact le_rfl
  | succ i ih => exact add_nonneg ih (sq_nonneg _)

private theorem first (m : Nat) : row m 0 ≠ 0 := by
  cases m with
  | zero => decide
  | succ m =>
    rw [row, if_pos (Nat.zero_le _), if_pos rfl]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_312910_c2.main := by
  constructor
  · intro m
    refine ⟨twice (row m) m, ?_⟩
    unfold number
    have h := twice (row m) m
    have h₀ := sq_nonneg (row m 0)
    have hz : row m 0 ^ 2 ≠ 0 := pow_ne_zero 2 (first m)
    have h₁ := nonneg (row m) m
    have h₂ := sq_nonneg (row m m)
    omega
  · decide
