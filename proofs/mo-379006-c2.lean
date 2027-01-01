import OMAStatements.S_mo_379006_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379006_c2.main := by
  intro A ha hm
  have hm' : A 0 0 * A 1 1 - A 1 0 * A 0 1 ≠ 0 := by rwa [mul_comm (A 1 0)]
  have hd1ne : (A 0 0 * A 1 1 - A 0 1 * A 1 0) / A 0 0 ≠ 0 := div_ne_zero hm ha
  refine ⟨!![1, 0, 0; A 1 0 / A 0 0, 1, 0;
      A 2 0 / A 0 0, (A 2 1 - A 2 0 * A 0 1 / A 0 0) / ((A 0 0 * A 1 1 - A 0 1 * A 1 0) / A 0 0), 1],
    !![A 0 0, 0, 0; 0, (A 0 0 * A 1 1 - A 0 1 * A 1 0) / A 0 0, 0; 0, 0,
      A 2 2 - A 2 0 * A 0 2 / A 0 0 - (A 2 1 - A 2 0 * A 0 1 / A 0 0) *
        (A 1 2 - A 1 0 * A 0 2 / A 0 0) / ((A 0 0 * A 1 1 - A 0 1 * A 1 0) / A 0 0)],
    !![1, A 0 1 / A 0 0, A 0 2 / A 0 0; 0, 1,
      (A 1 2 - A 1 0 * A 0 2 / A 0 0) / ((A 0 0 * A 1 1 - A 0 1 * A 1 0) / A 0 0); 0, 0, 1],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try field_simp) <;> ring
