import OMAStatements.S_mo_404475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (((1:ℕ) : ℂ) ^ 2 / (2 * 2))) = Complex.I := by
    have : 2 * (Real.pi:ℂ) * Complex.I * (((1:ℕ) : ℂ) ^ 2 / (2 * 2)) = (Real.pi / 2 : ℝ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have h2 : Complex.exp (2 * Real.pi * Complex.I * (((2:ℕ) : ℂ) ^ 2 / (2 * 2))) = 1 := by
    have : 2 * (Real.pi:ℂ) * Complex.I * (((2:ℕ) : ℂ) ^ 2 / (2 * 2)) = (1:ℕ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hs : Finset.Icc (1:ℕ) 2 = {1, 2} := by decide
  rw [hs, Finset.sum_pair (by norm_num), h1, h2]
  push_cast
  ring
