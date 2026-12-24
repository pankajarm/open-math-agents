import OMAStatements.S_mo_223350

theorem OMA.solution : type_of% @OMA.S_mo_223350.main := by
  intro G V _ _ _ _ ρ c hc
  classical
  refine ⟨-((Fintype.card G : ℂ)⁻¹) • ∑ h, c h, fun g => ?_⟩
  have key : ∑ h, c h = (Fintype.card G : ℂ) • c g + ρ g (∑ h, c h) := by
    have e : ∑ h, c (g * h) = ∑ h, c h := Equiv.sum_comp (Equiv.mulLeft g) c
    calc ∑ h, c h = ∑ h, c (g * h) := e.symm
      _ = _ := by
        simp only [hc, Finset.sum_add_distrib, map_sum, Finset.sum_const, Finset.card_univ]
        rw [← Nat.cast_smul_eq_nsmul ℂ]
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : (Fintype.card G : ℂ) • c g = ∑ h, c h - ρ g (∑ h, c h) := by
    rw [eq_sub_iff_add_eq, ← key]
  calc c g = (Fintype.card G : ℂ)⁻¹ • ((Fintype.card G : ℂ) • c g) := by
        rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = _ := by rw [h2, map_smul, smul_sub, neg_smul, neg_smul]; abel
