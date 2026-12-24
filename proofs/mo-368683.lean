import OMAStatements.S_mo_368683

theorem OMA.solution : type_of% @OMA.S_mo_368683.main := by
  intro R M G _ _ _ _ _ ρ x
  refine ⟨Submodule.span R (Set.range fun g : G => ρ g x), ?_, ?_, ?_⟩
  · exact Submodule.fg_span (Set.finite_range _)
  · exact Submodule.subset_span ⟨1, by simp⟩
  · intro g y hy
    have h : Submodule.span R (Set.range fun g : G => ρ g x) ≤
        (Submodule.span R (Set.range fun g : G => ρ g x)).comap (ρ g) := by
      rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      have : ρ g (ρ h x) = ρ (g * h) x := by rw [map_mul]; rfl
      rw [this]
      exact Submodule.subset_span ⟨g * h, rfl⟩
    exact h hy
