import OMAStatements.S_mo_449465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449465.main := by
  intro d e
  refine ⟨⟨1, (2:ℚ) • 1, isUnit_one, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det]; simp
  · simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_449465.mulT]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [d, e, OMA.S_mo_449465.mulT]
  · rintro ⟨a, b, h⟩
    have := congrFun (congrFun h 1) 0
    simp [d, e, OMA.S_mo_449465.mulT, OMA.S_mo_449465.gauge, Matrix.mul_apply, Fin.sum_univ_two] at this
