import OMAStatements.S_mo_316450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316450.main := by
  refine ⟨by decide, ?_⟩
  intro c hc
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-c) := by linarith
  have h2 : Real.log (1 / 2) ≤ -c := by
    have := Real.log_le_log (by norm_num) h1
    rwa [Real.log_exp] at this
  rw [one_div, Real.log_inv] at h2
  linarith
