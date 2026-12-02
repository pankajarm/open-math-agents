import OMAStatements.S_mo_229904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229904.main := by
  refine ⟨fun H => ?_, fun a b c hac => ?_⟩
  · have h := congrFun (congrFun (H 1 2 5 (by norm_num)) 0) 1
    simp [OMA.S_mo_229904.x₁, OMA.S_mo_229904.x₂, Matrix.mul_apply, Fin.sum_univ_three] at h
    norm_num at h
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_229904.x₁, OMA.S_mo_229904.x₂, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try field_simp) <;> ring
