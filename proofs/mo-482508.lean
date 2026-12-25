import OMAStatements.S_mo_482508

theorem OMA.solution : type_of% @OMA.S_mo_482508.main := by
  intro K _ a b c h hne
  refine ⟨?_, ?_⟩
  · by_cases hb : b = 0
    · subst hb
      have ha : a = 0 := by
        have : a ^ 2 = 0 := by simpa using h
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      subst ha
      have hc : c ≠ 0 := by
        rcases hne with h1 | h1 | h1 <;> simp_all
      refine ⟨0, c, 1, 0, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hc]
    · refine ⟨b, -a, 0, 1, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hb
      · ring
      · linear_combination h
      · ring
      · ring
  · intro t ht h2
    have hc : c = 0 := by
      have : t * c = 0 := by linear_combination h2 - h
      rcases mul_eq_zero.mp this with h3 | h3
      · exact absurd h3 ht
      · exact h3
    subst hc
    have : a ^ 2 = 0 := by simpa using h
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this, rfl⟩
