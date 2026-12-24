import OMAStatements.S_mo_293805

theorem OMA.solution : type_of% @OMA.S_mo_293805.main := by
  intro R _ b x
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers b) (Localization.Away b) x]
  constructor
  · rintro ⟨⟨m, ⟨n, rfl⟩⟩, h⟩
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨⟨b ^ n, ⟨n, rfl⟩⟩, h⟩
