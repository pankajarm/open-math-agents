import OMAStatements.S_mo_432692

theorem OMA.solution : type_of% @OMA.S_mo_432692.main := by
  intro n q a b t ht0 ht1 H
  refine ⟨by simp [H], fun h => by simp [H, h], fun h => by simp [H, h]; ring, fun h => ?_, fun ha hb h1 h2 => ?_⟩
  · have hs : (1 - 2*t)^2 ≤ 1 := by nlinarith
    have : (H a)^2 ≤ a^2 := by
      simp only [H, mul_pow]
      nlinarith [sq_nonneg a]
    linarith
  · have hab : a^2 = b^2 := by linarith
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
