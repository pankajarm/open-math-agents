import OMAStatements.S_mo_236505
import Mathlib

namespace OMA.W291

noncomputable def pd : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1/4, 0, 0], ![0, 0, 0, 1/4], ![1/4, 0, 0, 0], ![0, 0, 1/4, 0]]

noncomputable def qd : Fin 4 → Fin 4 → ℝ :=
  ![![5/32, 1/32, 1/32, 1/32], ![1/32, 5/32, 1/32, 1/32],
    ![1/32, 1/32, 5/32, 1/32], ![1/32, 1/32, 1/32, 5/32]]

noncomputable def P : OMA.S_mo_236505.JointHistogram where
  density := pd
  nonnegative := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [pd]
  x_uniform := by
    intro i; fin_cases i <;> norm_num [pd, Fin.sum_univ_succ]
  y_uniform := by
    intro j; fin_cases j <;> norm_num [pd, Fin.sum_univ_succ]

noncomputable def Q : OMA.S_mo_236505.JointHistogram where
  density := qd
  nonnegative := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [qd]
  x_uniform := by
    intro i; fin_cases i <;> norm_num [qd, Fin.sum_univ_succ]
  y_uniform := by
    intro j; fin_cases j <;> norm_num [qd, Fin.sum_univ_succ]

end OMA.W291

theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  refine ⟨OMA.W291.P, OMA.W291.Q, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_236505.correlation, OMA.W291.P, OMA.W291.pd, Fin.sum_univ_succ]
    norm_num
  · simp [OMA.S_mo_236505.correlation, OMA.W291.P, OMA.W291.pd, OMA.W291.Q, OMA.W291.qd,
      Fin.sum_univ_succ]
    norm_num
  · simp [OMA.S_mo_236505.mutualInformation, OMA.W291.P, OMA.W291.pd, OMA.W291.Q,
      OMA.W291.qd, Fin.sum_univ_succ]
    norm_num
    have h1 : Real.log (5/2) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    have h2 : Real.log (1/2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have h3 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h4 : Real.log 2⁻¹ < 0 := by rw [← one_div]; exact h2
    linarith

