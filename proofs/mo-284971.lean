import OMAStatements.S_mo_284971

theorem OMA.solution : type_of% @OMA.S_mo_284971.main := by
  intro X Y _ _ _ _ r hr hs
  constructor
  · rintro ⟨e, -, he⟩
    exact he.injective
  · intro hi
    let h : X ≃ₜ Y := (Equiv.ofBijective r ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hr
      hr.isClosedMap
    refine ⟨h.symm, h.symm.continuous, fun x => h.symm_apply_apply x⟩
