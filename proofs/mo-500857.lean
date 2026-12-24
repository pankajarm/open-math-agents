import OMAStatements.S_mo_500857

theorem OMA.solution : type_of% @OMA.S_mo_500857.main := by
  intro n U V A B D hVU hB
  subst hB
  rw [Matrix.trace_add, Matrix.trace_mul_cycle, hVU, Matrix.one_mul]
  ring
