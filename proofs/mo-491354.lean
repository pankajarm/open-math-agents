import OMAStatements.S_mo_491354

theorem OMA.solution : type_of% @OMA.S_mo_491354.main := by
  intro A B K _ _ _ d δ ε hε hx hF
  obtain ⟨x, hx⟩ := hx
  obtain ⟨F, hF⟩ := hF
  have h1 := hF x
  rw [hx, map_one] at h1
  have h2 := hε (F x)
  rw [← h1, map_one] at h2
  exact one_ne_zero h2
