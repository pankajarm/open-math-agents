import OMAStatements.S_mo_184288

theorem OMA.solution : type_of% @OMA.S_mo_184288.main := by
  intro H _ _ K _
  exact Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
