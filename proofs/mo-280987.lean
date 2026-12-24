import OMAStatements.S_mo_280987

theorem OMA.solution : type_of% @OMA.S_mo_280987.main := by
  intro K _ a b c d
  constructor
  · rintro ⟨h1, h2⟩
    have hb : b = c + d - a := by linear_combination h1
    subst hb
    have h3 : (a - c) * (a - d) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp h3 with h | h
    · left; constructor
      · linear_combination h
      · linear_combination -h
    · right; constructor
      · linear_combination h
      · linear_combination -h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩
