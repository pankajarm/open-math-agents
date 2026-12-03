import OMAStatements.S_mo_262560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have hA0 : A ≠ 0 := by intro h; rw [h, norm_zero] at hA; exact zero_ne_one hA
  have hB0 : B ≠ 0 := by intro h; rw [h, norm_zero] at hB; exact zero_ne_one hB
  have hBA : B / A ≠ 0 := div_ne_zero hB0 hA0
  have hn : ‖B / A‖ = 1 := by rw [norm_div, hA, hB, div_one]
  refine ⟨fun t => A * Complex.exp (↑t * Complex.log (B / A)), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · simp
  · simp [Complex.exp_log hBA]; field_simp
  · intro t
    rw [norm_mul, hA, one_mul, Complex.norm_exp]
    simp [Complex.log_re, hA, hB]
