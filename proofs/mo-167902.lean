import OMAStatements.S_mo_167902

theorem OMA.solution : type_of% @OMA.S_mo_167902.main := by
  intro R _ ι p x
  exact Submodule.mem_iInf p
