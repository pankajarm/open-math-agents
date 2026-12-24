import OMAStatements.S_mo_455041

theorem OMA.solution : type_of% @OMA.S_mo_455041.main := by
  intro X
  exact ⟨X.presentation, CompHaus.presentation.π X,
    (CompHaus.epi_iff_surjective _).1 (CompHaus.presentation.epi_π X)⟩
