import OMAStatements.S_mo_121589
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_121589.main := by
  intro m τ
  have h : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ + 1)
      = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ + 1))
    = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ)
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
