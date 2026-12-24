import OMAStatements.S_mo_307015

theorem OMA.solution : type_of% @OMA.S_mo_307015.main := by
  intro V _ _ _ m h
  have h0 : ∀ x y, m x y = 0 := by
    intro x y
    have h1 := h x y
    simp only [map_add, LinearMap.add_apply] at h1
    have h2 : (2:ℚ) • m x y = 0 := by
      rw [two_smul]
      have : m x y + m x y + (m x y + m x y) - (m x y + m x y) = 0 := by rw [h1]; simp
      simpa using this
    rcases smul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact h3
  refine ⟨h0, ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact hx ((he x).symm.trans (h0 e x))
