import OMAStatements.S_mo_53739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨fun x hx => ?_, by norm_num, by norm_num, by norm_num⟩
  have hne : x + c ≠ 0 := by positivity
  have h : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id' x).add_const c
  constructor
  · refine (h.inv hne).congr_deriv ?_
    field_simp
  · have h2 : HasDerivAt (fun y : ℝ => (y + c) ^ 2) (2 * (x + c)) x := by
      have := h.pow 2
      refine this.congr_deriv ?_
      simp
    refine (h2.inv (pow_ne_zero 2 hne)).neg.congr_deriv ?_
    field_simp
