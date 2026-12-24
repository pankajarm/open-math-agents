import OMAStatements.S_mo_453912

theorem OMA.solution : type_of% @OMA.S_mo_453912.main := by
  intro s h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [pow_two] at h1 h2
  have hy : s.im * (2 * s.re - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hy with hy | hy
  · rw [hy] at h1
    nlinarith [sq_nonneg (2 * s.re - 1)]
  · linarith
