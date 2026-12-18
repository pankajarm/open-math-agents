import OMAStatements.S_mo_359195

theorem OMA.solution : type_of% @OMA.S_mo_359195.main := by
  intro X Y
  have h1 : Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Nonempty (X ≃ Y) :=
    ⟨fun ⟨e⟩ => ⟨Equiv.ofFreeGroupEquiv e⟩, fun ⟨e⟩ => ⟨FreeGroup.freeGroupCongr e⟩⟩
  exact ⟨h1, h1.trans Cardinal.eq.symm⟩
