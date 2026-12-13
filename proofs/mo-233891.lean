import OMAStatements.S_mo_233891

/-! Existence: `AlgebraicClosure K`; uniqueness: `IsAlgClosure.equiv`. -/

theorem OMA.solution : type_of% @OMA.S_mo_233891.main :=
  ⟨fun K _ => ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance⟩,
    fun K L₁ L₂ _ _ _ _ _ _ _ => ⟨IsAlgClosure.equiv K L₁ L₂⟩⟩
