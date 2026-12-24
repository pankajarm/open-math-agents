import OMAStatements.S_mo_436835

theorem OMA.solution : type_of% @OMA.S_mo_436835.main := by
  intro K _ N
  refine ⟨fun x => ⟨(x, 0), rfl⟩, fun p => rfl, ?_⟩
  rintro ⟨s, h1, h2⟩
  have e := congrArg Prod.snd (h2 1)
  simp only [N, map_zero, Prod.snd_zero] at e
  rw [h1 1] at e
  exact one_ne_zero e
