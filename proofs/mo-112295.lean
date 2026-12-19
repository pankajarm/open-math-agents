import OMAStatements.S_mo_112295

theorem OMA.solution : type_of% @OMA.S_mo_112295.main := by
  intro f hf hne
  exact hf.inv hne
