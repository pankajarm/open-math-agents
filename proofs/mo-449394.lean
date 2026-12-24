import OMAStatements.S_mo_449394

theorem OMA.solution : type_of% @OMA.S_mo_449394.main := by
  intro x y z h
  by_cases hx : x = 0
  · subst hx
    have hz : z = 0 := by
      have : z ^ 2 = 0 := by rw [← h]; ring
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    subst hz
    exact Or.inr ⟨0, by ring, by ring⟩
  · left
    refine ⟨z / x, by field_simp, ?_⟩
    field_simp
    linear_combination h
