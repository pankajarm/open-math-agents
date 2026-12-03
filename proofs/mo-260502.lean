import OMAStatements.S_mo_260502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro c hc
  have key : ∀ x : ℝ, ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑' n : ℤ, ‖c n‖ := by
    intro x
    have hn : ∀ n : ℤ, ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = ‖c n‖ := by
      intro n
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hs : Summable (fun n : ℤ => ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖) := by
      simpa only [hn] using hc
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    simp only [hn, le_refl]
  refine ⟨key, fun f hf => ?_⟩
  filter_upwards [hf] with x hx
  rw [hx]
  exact key x
