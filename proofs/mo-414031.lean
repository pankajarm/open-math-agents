import OMAStatements.S_mo_414031

theorem OMA.solution : type_of% @OMA.S_mo_414031.main := by
  intro d hd
  simp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h x
    have : d = 5 := by linarith
    subst this
    ring
  · intro h
    have h0 := h 0
    have key : d * (d - 5) * (d ^ 2 - 5 * d + 10) = 0 := by
      simp only [neg_zero] at h0
      linear_combination (-12 : ℚ) * h0
    rcases mul_eq_zero.mp key with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · linarith
    · nlinarith [sq_nonneg (d - 5/2)]
  · intro h x
    have : d = 5 := by linarith
    subst this
    ring
