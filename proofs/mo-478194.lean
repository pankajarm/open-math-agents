import OMAStatements.S_mo_478194

theorem OMA.solution : type_of% @OMA.S_mo_478194.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _
    exact ⟨Matrix.GeneralLinearGroup.det_surjective,
      ⟨QuotientGroup.quotientKerEquivOfSurjective _ Matrix.GeneralLinearGroup.det_surjective⟩⟩
  · intro K _ c
    rw [Matrix.det_smul]
    simp only [Fintype.card_fin, Matrix.det_one, mul_one]
    constructor
    · intro h
      have : (c - 1) * (c + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · left; linear_combination h'
      · right; linear_combination h'
    · rintro (rfl | rfl) <;> ring
  · intro G _ c h1 h2 h3 mul
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨g, ε⟩ ⟨h, δ⟩ ⟨k, η⟩
      simp only [mul, Prod.mk.injEq]
      exact ⟨mul_assoc _ _ _, by linear_combination h3 g h k⟩
    · rintro ⟨g, ε⟩
      simp [mul, h1, h2]
    · rintro ⟨g, ε⟩
      refine ⟨(g⁻¹, -(c g g⁻¹) - ε), ?_, ?_⟩
      · simp only [mul, Prod.mk.injEq]
        exact ⟨mul_inv_cancel g, by ring⟩
      · have := h3 g g⁻¹ g
        simp only [mul_inv_cancel, inv_mul_cancel, h1, h2, add_zero] at this
        simp only [mul, Prod.mk.injEq]
        exact ⟨inv_mul_cancel g, by linear_combination (-1 : ZMod 2) * this⟩
    · rintro ε ⟨g, δ⟩
      simp only [mul, h1, h2, one_mul, mul_one, add_zero, Prod.mk.injEq]
      exact ⟨trivial, add_comm _ _⟩
  · intro K _ M
    constructor
    · intro h
      obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_of_commute_single (M := M)
        (fun i j _ => (h _).symm)
      exact ⟨r, by rw [← hr, Matrix.smul_one_eq_diagonal]; rfl⟩
    · rintro ⟨c, rfl⟩ A
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
