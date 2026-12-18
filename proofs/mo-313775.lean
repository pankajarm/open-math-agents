import OMAStatements.S_mo_313775

open OMA.S_mo_313775 WeierstrassCurve

private lemma K_le_subalg : ∀ z ∈ K, ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I := by
  intro z hz
  let S : IntermediateField ℚ ℂ :=
    { carrier := {w : ℂ | ∃ a b : ℚ, w = (a : ℂ) + (b : ℂ) * Complex.I}
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
        push_cast
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (b₁ : ℂ) * (b₂ : ℂ) * hI
      one_mem' := ⟨1, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        by_cases h : a = 0 ∧ b = 0
        · rcases h with ⟨rfl, rfl⟩
          exact ⟨0, 0, by simp⟩
        · have hd : a ^ 2 + b ^ 2 ≠ 0 := by
            intro h0
            have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
            have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
            exact h ⟨ha, hb⟩
          refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
          have hdC : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
          have hne : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
            intro h0
            have hre := congr_arg Complex.re h0
            have him := congr_arg Complex.im h0
            simp at hre him
            exact h ⟨by exact_mod_cast hre, by exact_mod_cast him⟩
          apply inv_eq_of_mul_eq_one_right
          push_cast
          field_simp [hdC]
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination -(b : ℂ) ^ 2 * hI
      algebraMap_mem' := fun q => ⟨q, 0, by simp⟩ }
  have hKS : K ≤ S := by
    rw [K, IntermediateField.adjoin_le_iff]
    rintro w rfl
    exact ⟨0, 1, by simp⟩
  exact hKS hz

private lemma sqrt2_not_mem_K : ((Real.sqrt 2 : ℝ) : ℂ) ∉ K := by
  intro hmem
  obtain ⟨a, b, hab⟩ := K_le_subalg _ hmem
  have him := congr_arg Complex.im hab
  simp at him
  have hb : b = 0 := by exact_mod_cast him.symm
  subst hb
  have hre := congr_arg Complex.re hab
  simp at hre
  exact irrational_sqrt_two ⟨a, hre.symm⟩

private lemma twoTorsion_x_sq : ∀ x y : ℂ, affineTwoTorsion x y → x ^ 2 = 0 ∨ x ^ 2 = 2 := by
  intro x y ⟨hns, h2⟩
  have h2' : (WeierstrassCurve.Affine.Point.some x y hns : EC.Point) +
      WeierstrassCurve.Affine.Point.some x y hns = 0 := by
    simpa [two_nsmul] using h2
  have hneg : WeierstrassCurve.Affine.Point.some x y hns =
      -WeierstrassCurve.Affine.Point.some x y hns := eq_neg_of_add_eq_zero_left h2'
  have hy : y = -y := by
    have := WeierstrassCurve.Affine.Point.neg_some hns
    rw [this] at hneg
    have hinj := WeierstrassCurve.Affine.Point.some.inj hneg
    simpa [EC, E] using hinj.2
  have hy0 : y = 0 := by
    have : (2 : ℂ) * y = 0 := by linear_combination hy
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have heq : EC.Equation x y := hns.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp [EC, E, hy0] at heq
  have hfac : x * (x ^ 2 - 2) = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp hfac with hx0 | hx2
  · left; simp [hx0]
  · right; linear_combination hx2

private lemma sqrt2_mem_torsionField : ((Real.sqrt 2 : ℝ) : ℂ) ∈ torsionField := by
  have h2t : affineTwoTorsion ((Real.sqrt 2 : ℝ) : ℂ) 0 := by
    have heq : EC.Equation ((Real.sqrt 2 : ℝ) : ℂ) 0 := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [EC, E]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      linear_combination -((Real.sqrt 2 : ℝ) : ℂ) * hsq
    have hns : EC.Nonsingular ((Real.sqrt 2 : ℝ) : ℂ) 0 := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      refine ⟨heq, Or.inl ?_⟩
      simp [EC, E]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [hsq]
      norm_num
    refine ⟨hns, ?_⟩
    rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    simp [EC, E]
  exact (le_sup_right : _ ≤ torsionField)
    (IntermediateField.subset_adjoin ℚ _ ⟨((Real.sqrt 2 : ℝ) : ℂ), 0, h2t, Or.inl rfl⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313775.main) := by
  intro heq
  have hweber_le_K : weberField ≤ K := by
    unfold weberField
    refine sup_le le_rfl ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨x, y, h2t, rfl⟩
    rcases twoTorsion_x_sq x y h2t with h0 | h2
    · rw [h0]; exact K.zero_mem
    · rw [h2]; exact K.algebraMap_mem 2
  have hmem : ((Real.sqrt 2 : ℝ) : ℂ) ∈ K := hweber_le_K (heq ▸ sqrt2_mem_torsionField)
  exact sqrt2_not_mem_K hmem
