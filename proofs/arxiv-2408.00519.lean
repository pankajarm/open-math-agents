import OMAStatements.S_arxiv_2408_00519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_00519.main := by
  intro α ν x hα h
  have hα2 : 0 < α ^ 2 := by positivity
  have h1 : 4 * x ^ 2 - 4 * ν * x - α ^ 2 ≤ 0 := by
    have : (4 * x ^ 2 / α ^ 2 - 4 * ν * x / α ^ 2 - 1) * α ^ 2 = 4 * x ^ 2 - 4 * ν * x - α ^ 2 := by
      field_simp
    rw [← this]
    exact mul_nonpos_of_nonpos_of_nonneg h hα2.le
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ ν ^ 2 + α ^ 2 by positivity)
  have hs0 := Real.sqrt_nonneg (ν ^ 2 + α ^ 2)
  set s := Real.sqrt (ν ^ 2 + α ^ 2)
  have h2 : (2 * x - ν) ^ 2 ≤ s ^ 2 := by nlinarith
  have h4 := abs_le_of_sq_le_sq' h2 hs0
  constructor <;> linarith [h4.1, h4.2]

