import OMAStatements.S_mo_115747

theorem OMA.solution : type_of% @OMA.S_mo_115747.main := by
  intro Ω _ μ X Y hX hY h
  exact ProbabilityTheory.IndepFun.variance_add hX hY h
