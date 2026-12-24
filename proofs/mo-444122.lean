import OMAStatements.S_mo_444122

theorem OMA.solution : type_of% @OMA.S_mo_444122.main := by
  intro V _ _ E h0 hE
  dsimp only
  refine ⟨fun t ht => ?_, fun x y => ?_⟩
  · rw [h0]
    have : 0 < t ^ 2 := by positivity
    linarith
  · by_cases h : x.1 = 0 ∧ y.1 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h.1, h.2]
      have := hE ((1:ℝ) • x.2 + (0:ℝ) • y.2)
      nlinarith
    · refine ⟨y.1, -x.1, ?_, ?_⟩
      · by_contra hc
        push Not at hc
        exact h ⟨by linarith [hc.2], hc.1⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have := hE (y.1 • x.2 + (-x.1) • y.2)
        have e : y.1 * x.1 + -x.1 * y.1 = 0 := by ring
        rw [e]
        nlinarith
