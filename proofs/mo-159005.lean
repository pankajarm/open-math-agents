import OMAStatements.S_mo_159005

theorem OMA.solution : type_of% @OMA.S_mo_159005.main := by
  intro R _ I
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g g' h h'
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨I.add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ h'), ?_, ?_⟩
    · simpa using I.mul_mem_left (g 0 1) h'
    · simpa using I.mul_mem_right (g' 0 1) h
  · intro g _ h
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, smul_eq_mul]
    exact I.mul_mem_left _ (I.neg_mem h)
  · intro x; simp
  · intro y; simp
  · intro t x
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
