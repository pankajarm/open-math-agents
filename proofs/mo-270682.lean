import OMAStatements.S_mo_270682

theorem OMA.solution : type_of% @OMA.S_mo_270682.main := by
  intro R _ φ
  exact PowerSeries.isUnit_iff_constantCoeff
