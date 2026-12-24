import OMAStatements.S_mo_499198

theorem OMA.solution : type_of% @OMA.S_mo_499198.main := by
  intro n c₁sq c₂ h hpos
  subst h
  nlinarith
