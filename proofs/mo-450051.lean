import OMAStatements.S_mo_450051

theorem OMA.solution : type_of% @OMA.S_mo_450051.main := by
  intro R _ x y z u v
  constructor <;> ring
