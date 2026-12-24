import OMAStatements.S_mo_406871

theorem OMA.solution : type_of% @OMA.S_mo_406871.main := by
  intro R S _ _ _
  refine ⟨TensorProduct.lid R S, ?_, ?_⟩
  · intro r s
    rw [TensorProduct.lid_tmul, Algebra.smul_def]
  · intro s
    rfl
