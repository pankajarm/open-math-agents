import OMAStatements.S_mo_308250

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308250.main) := by
  intro hmain
  have huniv : (Set.univ : Set ℝ) ∈ OMA.S_mo_308250.NumberSystems := by
    simp [OMA.S_mo_308250.NumberSystems]
  obtain ⟨reverse, hrev⟩ := hmain Set.univ Set.univ huniv huniv (fun _ _ => ⟨0, trivial⟩)
  have h0 := (hrev ⟨0, trivial⟩ ⟨0, trivial⟩).1
  exact h0.1 rfl
