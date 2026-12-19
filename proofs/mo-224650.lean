import OMAStatements.S_mo_224650

theorem OMA.solution : type_of% @OMA.S_mo_224650.main := by
  intro d k H _ I M _ _ _ _ _
  unfold OMA.S_mo_224650.HasBanachManifoldTopology
  refine ⟨⊥, Fin 0 → ℝ, inferInstance, ⟨inferInstance⟩, inferInstance, ?_, ?_⟩
  · exact @DiscreteTopology.toT2Space _ ⊥ (discreteTopology_bot _)
  · exact ⟨@ChartedSpace.ofDiscreteTopology _ _ ⊥ _ (discreteTopology_bot _) _⟩
