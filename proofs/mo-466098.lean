import OMAStatements.S_mo_466098

theorem OMA.solution : type_of% @OMA.S_mo_466098.main := by
  intro G X K _ _ _ Z _
  constructor
  · intro h g x hx
    have h1 := h g⁻¹ x
    rw [inv_inv] at h1
    by_contra hc
    rw [if_neg hc, if_pos hx] at h1
    exact zero_ne_one h1
  · intro h g x
    have e : (g⁻¹ • x ∈ Z ↔ x ∈ Z) := by
      constructor
      · intro hx
        have := h g _ hx
        rwa [smul_inv_smul] at this
      · intro hx
        exact h g⁻¹ x hx
    by_cases hx : x ∈ Z
    · rw [if_pos hx, if_pos (e.2 hx)]
    · rw [if_neg hx, if_neg (fun h' => hx (e.1 h'))]
