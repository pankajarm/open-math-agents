import OMAStatements.S_mo_267920

theorem OMA.solution : type_of% @OMA.S_mo_267920.main := by
  intro α _ _
  exact kuratowskiEmbedding.isometry α
