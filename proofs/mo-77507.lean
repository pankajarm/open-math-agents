import OMAStatements.S_mo_77507

theorem OMA.solution : type_of% @OMA.S_mo_77507.main := by
  intro R _ t u h
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · rw [Matrix.det_fin_three]
    simp
    linear_combination h
  · rw [Matrix.det_fin_three]
    simp
    linear_combination h
