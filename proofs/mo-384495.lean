import OMAStatements.S_mo_384495

theorem OMA.solution : type_of% @OMA.S_mo_384495.main := by
  intro K _ _ n A B h
  have h2 := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one] at h2
  simp at h2
  exact_mod_cast h2.symm
