import OMAStatements.S_mo_343798

namespace OMA.S_mo_343798_Proof

open OMA.S_mo_343798

private lemma J4_transpose : J4.transpose = -J4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4]

private lemma J4_mul_J4 : J4 * J4 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four]

private lemma isGSp4_J4 : isGSp4 J4 1 := by
  unfold isGSp4
  rw [J4_transpose, neg_mul, J4_mul_J4, neg_neg, one_mul, one_smul]

private lemma isGSp4_diag (t₁ t₂ ν : ℂ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    isGSp4 (gsp4Diag t₁ t₂ ν) ν := by
  unfold isGSp4
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J4, gsp4Diag, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;>
    field_simp [ht₁, ht₂]

private lemma stdBasisVec_mem (k : Fin 5) : stdBasisVec k ∈ stdSpace := by
  fin_cases k
  all_goals
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [stdBasisVec]
    · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, J4, stdBasisVec]

private lemma stdSpace_finrank : Module.finrank ℂ stdSpace = 5 := by
  let toFun : stdSpace →ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun X => ![X.1 0 2, X.1 0 1, X.1 2 3, X.1 0 3, X.1 1 2]
      map_add' := fun X Y => by
        ext k; fin_cases k <;> rfl
      map_smul' := fun c X => by
        ext k; fin_cases k <;> rfl }
  let invFun : (Fin 5 → ℂ) → stdSpace := fun v =>
    ⟨v 0 • stdBasisVec 0 + v 1 • stdBasisVec 1 + v 2 • stdBasisVec 2 +
      v 3 • stdBasisVec 3 + v 4 • stdBasisVec 4, by
      refine stdSpace.add_mem (stdSpace.add_mem (stdSpace.add_mem (stdSpace.add_mem ?_ ?_) ?_) ?_) ?_
      · exact stdSpace.smul_mem _ (stdBasisVec_mem 0)
      · exact stdSpace.smul_mem _ (stdBasisVec_mem 1)
      · exact stdSpace.smul_mem _ (stdBasisVec_mem 2)
      · exact stdSpace.smul_mem _ (stdBasisVec_mem 3)
      · exact stdSpace.smul_mem _ (stdBasisVec_mem 4)⟩
  let e : stdSpace ≃ₗ[ℂ] (Fin 5 → ℂ) :=
    LinearEquiv.ofLinear toFun
      { toFun := invFun
        map_add' := fun v w => by
          apply Subtype.ext
          dsimp only [invFun, Submodule.coe_add]
          simp only [Pi.add_apply, add_smul]
          abel
        map_smul' := fun c v => by
          apply Subtype.ext
          dsimp only [invFun, Submodule.coe_smul_of_tower, RingHom.id_apply]
          simp only [Pi.smul_apply, smul_eq_mul, smul_add, mul_smul] }
      (by
        ext v k
        fin_cases k <;> simp [toFun, invFun, stdBasisVec])
      (by
        ext X i j
        have hskew : ∀ a b : Fin 4, X.1 b a = -X.1 a b := fun a b => by
          have := congrFun (congrFun X.2.1 a) b
          simpa using this
        have hdiag : ∀ a : Fin 4, X.1 a a = 0 := fun a => by
          have h := hskew a a
          have : X.1 a a + X.1 a a = 0 := by linear_combination h
          have h2 : (2 : ℂ) * X.1 a a = 0 := by linear_combination this
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        have htr : X.1 2 0 + X.1 3 1 - X.1 0 2 - X.1 1 3 = 0 := by
          have h := X.2.2
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, J4] at h
          linear_combination h
        have h13 : X.1 1 3 = -X.1 0 2 := by
          have h20 := hskew 0 2
          have h31 := hskew 1 3
          have h2 : (2 : ℂ) * (X.1 1 3 + X.1 0 2) = 0 := by
            linear_combination -htr + h20 + h31
          have := (mul_eq_zero.mp h2).resolve_left two_ne_zero
          linear_combination this
        fin_cases i <;> fin_cases j <;>
          simp [toFun, invFun, stdBasisVec, hdiag, h13,
            hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3])
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma stdAction_mem (g : Matrix (Fin 4) (Fin 4) ℂ) (ν : ℂ) (hg : isGSp4 g ν)
    (X : Matrix (Fin 4) (Fin 4) ℂ) (hX : X ∈ stdSpace) :
    stdAction g ν X ∈ stdSpace := by
  rcases hX with ⟨hX1, hX2⟩
  refine ⟨?_, ?_⟩
  · unfold stdAction
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX1, neg_mul, mul_neg, smul_neg, Matrix.mul_assoc]
  · unfold stdAction
    rw [Matrix.mul_smul, Matrix.trace_smul]
    have hcyc : Matrix.trace (J4 * (g * X * g.transpose)) =
        Matrix.trace (g.transpose * J4 * g * X) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [hcyc, hg, Matrix.smul_mul, Matrix.trace_smul, hX2, smul_zero, smul_zero]

private lemma stdAction_diag (t₁ t₂ ν : ℂ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (hν : ν ≠ 0) :
    stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 0) = stdBasisVec 0 ∧
    stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 1) = (ν⁻¹ * t₁ * t₂) • stdBasisVec 1 ∧
    stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 2) = (ν * t₁⁻¹ * t₂⁻¹) • stdBasisVec 2 ∧
    stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 3) = (t₁ * t₂⁻¹) • stdBasisVec 3 ∧
    stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 4) = (t₁⁻¹ * t₂) • stdBasisVec 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdAction, gsp4Diag, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.diagonal] <;>
      field_simp [ht₁, ht₂, hν]

set_option maxHeartbeats 800000 in
private lemma stdAction_J4 :
    stdAction J4 1 (stdBasisVec 0) = stdBasisVec 0 ∧
    stdAction J4 1 (stdBasisVec 1) = stdBasisVec 2 ∧
    stdAction J4 1 (stdBasisVec 2) = stdBasisVec 1 ∧
    stdAction J4 1 (stdBasisVec 3) = stdBasisVec 4 ∧
    stdAction J4 1 (stdBasisVec 4) = stdBasisVec 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdAction, J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

private lemma differentiable_inv_Gammaℝ : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) := by
  have heq : (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) =
      fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹ := by
    ext s
    rw [Complex.Gammaℝ_def, mul_inv, ← Complex.cpow_neg]
    ring_nf
  rw [heq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : Differentiable ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) :=
    (differentiable_id.div_const 2).const_cpow (Or.inl hpi)
  have h2 : Differentiable ℂ (fun s : ℂ => (Complex.Gamma (s / 2))⁻¹) := by
    have hinv : Differentiable ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) := by
      simpa [one_div] using Complex.differentiable_one_div_Gamma
    exact hinv.comp (differentiable_id.div_const 2)
  exact h1.mul h2

private lemma differentiable_inv_Gammaℂ : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℂ s)⁻¹) := by
  have heq : (fun s : ℂ => (Complex.Gammaℂ s)⁻¹) =
      fun s : ℂ => (Complex.Gammaℝ s)⁻¹ * (Complex.Gammaℝ (s + 1))⁻¹ := by
    ext s
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
  rw [heq]
  exact differentiable_inv_Gammaℝ.mul
    (differentiable_inv_Gammaℝ.comp (differentiable_id.add (differentiable_const 1)))

private lemma Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
    (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))

private lemma part4 (k₁ k₂ : ℕ) (hk₂ : 2 ≤ k₂) (hk₁ : k₂ ≤ k₁) :
    (∀ s : ℂ, spinLFactor k₁ k₂ s =
      Complex.Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2) *
      Complex.Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2 + 1) *
      (Complex.Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2) *
       Complex.Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2 + 1))) ∧
    (∀ s : ℂ, stdLFactor k₁ k₂ s =
      Complex.Gammaℝ s *
      (Complex.Gammaℝ (s + (k₁ : ℂ) - 1) * Complex.Gammaℝ (s + (k₁ : ℂ) - 1 + 1)) *
      (Complex.Gammaℝ (s + (k₂ : ℂ) - 2) * Complex.Gammaℝ (s + (k₂ : ℂ) - 2 + 1))) ∧
    Differentiable ℂ (fun s => (spinLFactor k₁ k₂ s)⁻¹) ∧
    Differentiable ℂ (fun s => (stdLFactor k₁ k₂ s)⁻¹) ∧
    (∀ s : ℂ, 0 < s.re → spinLFactor k₁ k₂ s ≠ 0 ∧ stdLFactor k₁ k₂ s ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [spinLFactor, Complex.Gammaℝ_mul_Gammaℝ_add_one, Complex.Gammaℝ_mul_Gammaℝ_add_one]
  · intro s
    rw [stdLFactor, Complex.Gammaℝ_mul_Gammaℝ_add_one, Complex.Gammaℝ_mul_Gammaℝ_add_one]
  · have heq : (fun s => (spinLFactor k₁ k₂ s)⁻¹) =
        fun s => (Complex.Gammaℂ (s + ((k₁ + k₂ : ℂ) - 3) / 2))⁻¹ *
          (Complex.Gammaℂ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2))⁻¹ := by
      ext s; rw [spinLFactor, mul_inv]
    rw [heq]
    exact (differentiable_inv_Gammaℂ.comp (differentiable_id.add (differentiable_const _))).mul
      (differentiable_inv_Gammaℂ.comp (differentiable_id.add (differentiable_const _)))
  · have heq : (fun s => (stdLFactor k₁ k₂ s)⁻¹) =
        fun s => ((Complex.Gammaℝ s)⁻¹ * (Complex.Gammaℂ (s + (k₁ : ℂ) - 1))⁻¹) *
          (Complex.Gammaℂ (s + (k₂ : ℂ) - 2))⁻¹ := by
      ext s; rw [stdLFactor, mul_inv, mul_inv]
    rw [heq]
    exact (differentiable_inv_Gammaℝ.mul
      (differentiable_inv_Gammaℂ.comp
        ((differentiable_id.add (differentiable_const _)).sub (differentiable_const _)))).mul
      (differentiable_inv_Gammaℂ.comp
        ((differentiable_id.add (differentiable_const _)).sub (differentiable_const _)))
  · intro s hs
    have hk₂' : (2 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂
    have hk₁' : (k₂ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
    constructor
    · rw [spinLFactor]
      refine mul_ne_zero ?_ ?_
      · apply Gammaℂ_ne_zero_of_re_pos
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re,
          Complex.natCast_re, Complex.ofReal_re, Complex.re_ofNat]
        linarith
      · apply Gammaℂ_ne_zero_of_re_pos
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re,
          Complex.natCast_re, Complex.ofReal_re, Complex.one_re, Complex.re_ofNat]
        linarith
    · rw [stdLFactor]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
      · apply Gammaℂ_ne_zero_of_re_pos
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith
      · apply Gammaℂ_ne_zero_of_re_pos
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.re_ofNat]
        linarith

theorem main_proof : type_of% @OMA.S_mo_343798.main :=
  ⟨J4_transpose, J4_mul_J4, isGSp4_J4, isGSp4_diag, stdSpace_finrank,
    stdAction_mem, stdBasisVec_mem, stdAction_diag, stdAction_J4, part4⟩

end OMA.S_mo_343798_Proof

theorem OMA.solution : type_of% @OMA.S_mo_343798.main :=
  OMA.S_mo_343798_Proof.main_proof
