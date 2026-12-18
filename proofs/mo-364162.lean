import OMAStatements.S_mo_364162

theorem OMA.solution : type_of% @OMA.S_mo_364162.main := by
  intro K _ f S
  exact ⟨Metric.infDist_nonneg, fun h => Metric.infDist_zero_of_mem h⟩
