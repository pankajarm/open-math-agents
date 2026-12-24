import OMAStatements.S_mo_352685

theorem OMA.solution : type_of% @OMA.S_mo_352685.main := by
  intro a ha
  simp only
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have h1 : (a + -a + a + -a) ^ 2 / (4 * (a ^ 2 + (-a) ^ 2 + a ^ 2 + (-a) ^ 2)) = 0 := by
    ring_nf
  have h2 : ((a - a) ^ 2 + (-a - -a) ^ 2) / (4 * (a ^ 2 + (-a) ^ 2 + a ^ 2 + (-a) ^ 2)) = 0 := by
    ring_nf
  have h3 : (a - -a + a - -a) ^ 2 / (4 * (a ^ 2 + (-a) ^ 2 + a ^ 2 + (-a) ^ 2)) = 1 := by
    rw [div_eq_one_iff_eq (by positivity)]; ring
  have h4 : (a + -a - a - -a) ^ 2 / (4 * (a ^ 2 + (-a) ^ 2 + a ^ 2 + (-a) ^ 2)) = 0 := by
    ring_nf
  have h5 : (a - -a) ^ 2 / (2 * (a ^ 2 + (-a) ^ 2 + a ^ 2 + (-a) ^ 2)) = 1 / 2 := by
    field_simp; ring
  rw [h1, h2, h3, h4, h5]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.log_one, mul_zero, neg_zero, Real.log_zero, one_div, Real.log_inv]
  nlinarith
