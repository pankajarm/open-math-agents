import OMAStatements.S_mo_317257
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317257.main := by
  have eL : OMA.S_mo_317257.L = !![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have eΛ : OMA.S_mo_317257.Λ = !![0, -1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have eH : OMA.S_mo_317257.H = !![1, 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [eL, eΛ, eH]
  simp only [Matrix.mul_fin_two]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
