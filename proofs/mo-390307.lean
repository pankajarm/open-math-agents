import OMAStatements.S_mo_390307

theorem OMA.solution : type_of% @OMA.S_mo_390307.main := by
  intro K _ h2
  refine ⟨fun a b hab hamb => ?_, fun u hu => ?_⟩
  · rw [div_eq_one_iff_eq hab]
    constructor
    · intro h
      have : (2 : K) * b = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' h2
      · exact h'
    · intro h
      rw [h]
      ring
  · refine ⟨(1 + u) / 2, (1 - u) / 2, ?_, ?_, ?_⟩
    · have : (1 + u) / 2 + (1 - u) / 2 = 1 := by field_simp; ring
      rw [this]; exact one_ne_zero
    · have : (1 + u) / 2 - (1 - u) / 2 = u := by field_simp; ring
      rw [this]; exact hu
    · have h1 : (1 + u) / 2 + (1 - u) / 2 = 1 := by field_simp; ring
      have h3 : (1 + u) / 2 - (1 - u) / 2 = u := by field_simp; ring
      rw [h1, h3, div_one]
