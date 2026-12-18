import OMAStatements.S_mo_254325

open OMA.S_mo_254325 MvPowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_254325.main := by
  intro k _ a₁ a₂ b atFirst _ firstLocal _ firstBranch _
  have hb : b = 0 := by
    have hrel_b : coordinate b 0 * coordinate b 1 = baseScalar b (parameter b) := by
      unfold coordinate baseScalar
      rw [← map_mul, RingHom.comp_apply, Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_singleton (relation b))
    have hmap : atFirst (coordinate b 0) * atFirst (coordinate b 1) = baseScalar a₁ (parameter b) := by
      rw [← map_mul, hrel_b]
      exact atFirst.commutes (parameter b)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp firstBranch
    rw [← hr] at hmap
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (atFirst (coordinate b 0) * r)
    have hf_res : (constantCoeff f).fst = 0 := by
      have h1 : residue a₁ (atFirst (coordinate b 0) * r) = 0 := by
        rw [map_mul]
        have h0 : residue a₁ (atFirst (coordinate b 0)) = residue b (coordinate b 0) :=
          RingHom.congr_fun firstLocal (coordinate b 0)
        rw [h0]
        simp [residue, coordinate, seriesResidue]
      rw [← hf] at h1
      simpa [residue, seriesResidue] using h1
    have hmem : f * C (DualNumber.eps : DualNumber k) - C (parameter b) ∈ nodeIdeal a₁ := by
      rw [← Ideal.Quotient.eq]
      have h2 : Ideal.Quotient.mk (nodeIdeal a₁) (f * C (DualNumber.eps : DualNumber k)) =
          atFirst (coordinate b 0) * (r * epsilon a₁) := by
        rw [map_mul, hf, mul_assoc]
        rfl
      rw [h2, hmap]
      rfl
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
    have hg_fst : (constantCoeff g).fst = 0 := by
      let φ : Series k →+* MvPowerSeries (Fin 2) k :=
        MvPowerSeries.map (TrivSqZeroExt.fstHom k k k).toRingHom
      have hφ := congr_arg φ hg
      have hlhs : φ (f * C (DualNumber.eps : DualNumber k) - C (parameter b)) = 0 := by
        simp only [φ, map_sub, map_mul, MvPowerSeries.map_C, parameter,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.fstHom_apply,
          DualNumber.fst_eps, TrivSqZeroExt.fst_inr, map_zero, mul_zero, sub_self]
      rw [hlhs] at hφ
      have hrhs : φ (g * relation a₁) = φ g * (X 0 * X 1) := by
        simp only [φ, relation, parameter, map_mul, map_sub, MvPowerSeries.map_X,
          MvPowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inr, map_zero, sub_zero]
      rw [hrhs] at hφ
      have hX0 : (X (0 : Fin 2) : MvPowerSeries (Fin 2) k) ≠ 0 := by
        intro h0
        have := congr_arg (MvPowerSeries.coeff (Finsupp.single 0 1)) h0
        simp at this
      have hX1 : (X (1 : Fin 2) : MvPowerSeries (Fin 2) k) ≠ 0 := by
        intro h1
        have := congr_arg (MvPowerSeries.coeff (Finsupp.single 1 1)) h1
        simp at this
      have hφg : φ g = 0 :=
        (mul_eq_zero.mp hφ).resolve_right (mul_ne_zero hX0 hX1)
      have hcg := congr_arg constantCoeff hφg
      simpa [φ, MvPowerSeries.constantCoeff_map] using hcg
    have hconst := congr_arg (fun s => (constantCoeff s).snd) hg
    simp only [relation, map_sub, map_mul, constantCoeff_C, constantCoeff_X, zero_sub,
      mul_neg, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_mul,
      parameter, DualNumber.fst_eps, DualNumber.snd_eps, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inr, hf_res, hg_fst, mul_zero, zero_smul, zero_add] at hconst
    simp [MulOpposite.op_zero] at hconst
    exact hconst
  subst hb
  exact ⟨AlgEquiv.refl⟩
