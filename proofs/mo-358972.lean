import OMAStatements.S_mo_358972

theorem OMA.solution : type_of% @OMA.S_mo_358972.main := by
  intro G _ p m hp u χ a hu h hn
  by_contra ha
  have h1 := h ha
  have : Fact p.Prime := ⟨hp⟩
  have hx : orderOf (χ u) = p ^ (m+1) := by
    apply orderOf_eq_prime_pow
    · rw [← map_pow]; exact h1
    · rw [← map_pow, hu, map_one]
  apply hn
  rw [← hx]
  apply orderOf_dvd_of_pow_eq_one
  have := congrArg (fun f : G →* ℂˣ => f u) (pow_orderOf_eq_one χ)
  simp only [MonoidHom.pow_apply, MonoidHom.one_apply] at this
  exact this
