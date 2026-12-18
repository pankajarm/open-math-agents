import OMAStatements.S_mo_134483

theorem OMA.solution : type_of% @OMA.S_mo_134483.main := by
  intro V _ _ n v hn h
  have h2 : ((n : ℚ)) • v = 0 := by
    rw [Nat.cast_smul_eq_nsmul ℚ]; exact h
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast h3) hn
  · exact h3
