import OMAStatements.S_mo_373389

theorem OMA.solution : type_of% @OMA.S_mo_373389.main := by
  intro p _ hp a b c d u hu h
  have h1 : a * d - b * c = -1 := by
    have h2 : (a * d - b * c) * u = (-1) * u := by
      linear_combination h
    exact mul_right_cancel₀ hu h2
  refine ⟨h1, ?_⟩
  rw [h1]
  intro h3
  have h4 : ((2 : ℕ) : ZMod p) = 0 := by
    have : (2 : ZMod p) = 0 := by
      linear_combination -h3
    exact_mod_cast this
  rw [ZMod.natCast_eq_zero_iff] at h4
  have := Nat.le_of_dvd (by norm_num) h4
  omega
