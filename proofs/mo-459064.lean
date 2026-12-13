import OMAStatements.S_mo_459064
import Mathlib

-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459064.main) := by
  intro h
  have key : ∀ z : ℂ, z ≠ 0 → ‖z‖ * Real.sin (Complex.arg z) = z.im ∧ ‖z‖ * Real.cos (Complex.arg z) = z.re := by
    intro z hz
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [Complex.sin_arg, Complex.cos_arg hz]
    constructor <;> field_simp
  have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have h2 : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have h3 : (1 + 2 * Complex.I : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hs : ‖(1:ℂ)‖ * Real.sin (Complex.arg 1) + ‖2 * Complex.I‖ * Real.sin (Complex.arg (2 * Complex.I)) = 2 := by
    rw [(key _ h1).1, (key _ h2).1]; simp
  have hc : ‖(1:ℂ)‖ * Real.cos (Complex.arg 1) + ‖2 * Complex.I‖ * Real.cos (Complex.arg (2 * Complex.I)) = 1 := by
    rw [(key _ h1).2, (key _ h2).2]; simp
  have := h 1 (2 * Complex.I) h1 h2 h3 (by rw [hs]; norm_num)
  rw [hs, hc, Real.tan_eq_sin_div_cos] at this
  have k := key _ h3
  have hn : ‖(1 + 2 * Complex.I : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr h3
  have e1 : Real.sin (Complex.arg (1 + 2 * Complex.I)) = 2 / ‖(1 + 2 * Complex.I : ℂ)‖ := by
    rw [eq_div_iff hn, mul_comm, k.1]; simp
  have e2 : Real.cos (Complex.arg (1 + 2 * Complex.I)) = 1 / ‖(1 + 2 * Complex.I : ℂ)‖ := by
    rw [eq_div_iff hn, mul_comm, k.2]; simp
  rw [e1, e2] at this
  field_simp at this
  norm_num at this
