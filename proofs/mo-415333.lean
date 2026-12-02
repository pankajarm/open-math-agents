import OMAStatements.S_mo_415333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415333.main := by
  intro n
  have h1 : (2:ℝ) ^ (n + 2) = 2 * (2 * 2 ^ n) := by ring
  have h2 : (2:ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [h1, h2, Real.sin_two_mul, Real.cos_two_mul, Real.cos_sq']
  ring
