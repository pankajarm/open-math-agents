import OMAStatements.S_mo_457951

open MeasureTheory ProbabilityTheory OMA.S_mo_457951
open scoped unitInterval

private lemma eval_mean_zero (μ : Measure Path) [IsGaussian μ]
    (hcenter : (∫ x, x ∂μ) = 0) (t : I) :
    (∫ x, x t ∂μ) = 0 := by
  let ev : Path →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have hint : Integrable (fun x : Path => x) μ := IsGaussian.integrable_id
  have h1 : ∫ x, ev x ∂μ = ev (∫ x, x ∂μ) := ev.integral_comp_comm hint
  simpa [ev, hcenter] using h1

private lemma covariance_eq_integral_mul (μ : Measure Path) [IsGaussian μ]
    (hcenter : (∫ x, x ∂μ) = 0) (t s : I) :
    covariance (fun x : Path => x t) (fun x : Path => x s) μ = ∫ x, x t * x s ∂μ := by
  unfold covariance
  rw [eval_mean_zero μ hcenter t, eval_mean_zero μ hcenter s]
  simp

private noncomputable def rotCLM (θ : ℝ) : Path × Path →L[ℝ] Path × Path :=
  ContinuousLinearMap.prod
    ((Real.cos θ • ContinuousLinearMap.fst ℝ Path Path) +
      (Real.sin θ • ContinuousLinearMap.snd ℝ Path Path))
    (((-Real.sin θ) • ContinuousLinearMap.fst ℝ Path Path) +
      (Real.cos θ • ContinuousLinearMap.snd ℝ Path Path))

private lemma rotCLM_apply (θ : ℝ) (p : Path × Path) :
    rotCLM θ p = (Real.cos θ • p.1 + Real.sin θ • p.2,
      (-Real.sin θ) • p.1 + Real.cos θ • p.2) := rfl

private lemma map_rotCLM_eq (μ : Measure Path) [IsGaussian μ]
    (hcenter : (∫ x, x ∂μ) = 0) (θ : ℝ) :
    (μ.prod μ).map (rotCLM θ) = μ.prod μ := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map]
  let L1 : Path →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ Path Path)
  let L2 : Path →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ Path Path)
  have hL : ∀ p : Path × Path, L p = L1 p.1 + L2 p.2 := by
    intro p
    have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add]
    rfl
  let M1 : Path →L[ℝ] ℝ := Real.cos θ • L1 - Real.sin θ • L2
  let M2 : Path →L[ℝ] ℝ := Real.sin θ • L1 + Real.cos θ • L2
  have hLrot : ∀ p : Path × Path, (L.comp (rotCLM θ)) p = M1 p.1 + M2 p.2 := by
    intro p
    simp only [ContinuousLinearMap.comp_apply, rotCLM_apply, hL, map_add, map_smul,
      smul_eq_mul, M1, M2, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply]
    ring
  have hchar_split : ∀ (A B : Path →L[ℝ] ℝ) (F : Path × Path →L[ℝ] ℝ),
      (∀ p, F p = A p.1 + B p.2) →
      charFunDual (μ.prod μ) F = charFunDual μ A * charFunDual μ B := by
    intro A B F hF
    rw [charFunDual_apply, charFunDual_apply, charFunDual_apply]
    have hmul : ∀ p : Path × Path,
        Complex.exp (↑(F p) * Complex.I) =
          Complex.exp (↑(A p.1) * Complex.I) * Complex.exp (↑(B p.2) * Complex.I) := by
      intro p
      rw [hF p, Complex.ofReal_add, add_mul, Complex.exp_add]
    simp_rw [hmul]
    exact integral_prod_mul (μ := μ) (ν := μ)
      (fun x : Path => Complex.exp (↑(A x) * Complex.I))
      (fun y : Path => Complex.exp (↑(B y) * Complex.I))
  rw [hchar_split M1 M2 (L.comp (rotCLM θ)) hLrot, hchar_split L1 L2 L hL]
  have hmean : ∀ A : Path →L[ℝ] ℝ, ∫ x, A x ∂μ = 0 := fun A => by
    have h1 := A.integral_comp_comm (IsGaussian.integrable_id (μ := μ))
    simpa [hcenter] using h1
  have hchar_gauss : ∀ A : Path →L[ℝ] ℝ,
      charFunDual μ A = Complex.exp (-(↑(Var[A; μ]) / 2)) := by
    intro A
    rw [IsGaussian.charFunDual_eq, integral_complex_ofReal, hmean A]
    simp
  rw [hchar_gauss M1, hchar_gauss M2, hchar_gauss L1, hchar_gauss L2,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hvar_eq : Var[M1; μ] + Var[M2; μ] = Var[L1; μ] + Var[L2; μ] := by
    have hvar_int : ∀ A : Path →L[ℝ] ℝ, Var[A; μ] = ∫ x, (A x) ^ 2 ∂μ := fun A => by
      rw [variance_eq_integral A.continuous.measurable.aemeasurable]
      simp [hmean A]
    rw [hvar_int M1, hvar_int M2, hvar_int L1, hvar_int L2]
    have hint1 : Integrable (fun x => (L1 x) ^ 2) μ := by
      have h := (IsGaussian.memLp_id (μ := μ) 2 (by norm_num)).continuousLinearMap_comp L1
      exact h.integrable_sq
    have hint2 : Integrable (fun x => (L2 x) ^ 2) μ := by
      have h := (IsGaussian.memLp_id (μ := μ) 2 (by norm_num)).continuousLinearMap_comp L2
      exact h.integrable_sq
    have hintM1 : Integrable (fun x => (M1 x) ^ 2) μ := by
      have h := (IsGaussian.memLp_id (μ := μ) 2 (by norm_num)).continuousLinearMap_comp M1
      exact h.integrable_sq
    have hintM2 : Integrable (fun x => (M2 x) ^ 2) μ := by
      have h := (IsGaussian.memLp_id (μ := μ) 2 (by norm_num)).continuousLinearMap_comp M2
      exact h.integrable_sq
    rw [← integral_add hintM1 hintM2, ← integral_add hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [M1, M2, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hcast : (↑(Var[M1; μ]) : ℂ) + ↑(Var[M2; μ]) = ↑(Var[L1; μ]) + ↑(Var[L2; μ]) := by
    exact_mod_cast hvar_eq
  linear_combination -hcast / 2

theorem OMA.solution : type_of% @OMA.S_mo_457951.main := by
  intro μ _ hcenter g hg k hk B hB hgB hDB hkB hdensity t
  -- Step 1: F(θ) = ∫ p, (rotCLM θ p).2 t * g (rotCLM θ p).1 ∂(μ.prod μ) is identically 0
  let F : ℝ → ℝ := fun θ => ∫ p : Path × Path, (rotCLM θ p).2 t * g (rotCLM θ p).1 ∂(μ.prod μ)
  have hF_const : ∀ θ : ℝ, F θ = 0 := by
    intro θ
    dsimp only [F]
    have hmap := map_rotCLM_eq μ hcenter θ
    have hmeas : AEMeasurable (rotCLM θ) (μ.prod μ) := (rotCLM θ).continuous.measurable.aemeasurable
    have hchange : ∫ p : Path × Path, (rotCLM θ p).2 t * g (rotCLM θ p).1 ∂(μ.prod μ) =
        ∫ p : Path × Path, p.2 t * g p.1 ∂((μ.prod μ).map (rotCLM θ)) := by
      rw [integral_map hmeas]
      exact (((ContinuousMap.evalCLM ℝ t).continuous.comp continuous_snd).mul
        (hg.continuous.comp continuous_fst)).aestronglyMeasurable
    rw [hchange, hmap]
    have hswap : (fun p : Path × Path => p.2 t * g p.1) = fun p => g p.1 * p.2 t := by
      ext p; ring
    rw [hswap, integral_prod_mul (f := fun x : Path => g x) (g := fun y : Path => y t),
      eval_mean_zero μ hcenter t, mul_zero]
  -- Step 2: Differentiate F at θ = 0 under the integral sign
  let f : ℝ → Path × Path → ℝ := fun θ p => (rotCLM θ p).2 t * g (rotCLM θ p).1
  let f' : ℝ → Path × Path → ℝ := fun θ p =>
    ((-Real.cos θ * p.1 t - Real.sin θ * p.2 t) * g (rotCLM θ p).1) +
    ((rotCLM θ p).2 t * fderiv ℝ g (rotCLM θ p).1 ((-Real.sin θ) • p.1 + Real.cos θ • p.2))
  let bound : Path × Path → ℝ := fun p =>
    (‖p.1‖ + ‖p.2‖) * B + (‖p.1‖ + ‖p.2‖) * (B * (‖p.1‖ + ‖p.2‖))
  have hnorm_int : Integrable (fun x : Path => ‖x‖) μ := IsGaussian.integrable_id.norm
  have hnorm_sq_int : Integrable (fun x : Path => ‖x‖ ^ 2) μ :=
    (IsGaussian.memLp_id (μ := μ) 2 (by norm_num)).norm.integrable_sq
  have hbound_int : Integrable bound (μ.prod μ) := by
    have h1 : Integrable (fun p : Path × Path => ‖p.1‖) (μ.prod μ) :=
      hnorm_int.comp_fst μ
    have h2 : Integrable (fun p : Path × Path => ‖p.2‖) (μ.prod μ) :=
      hnorm_int.comp_snd μ
    have h1sq : Integrable (fun p : Path × Path => ‖p.1‖ ^ 2) (μ.prod μ) :=
      hnorm_sq_int.comp_fst μ
    have h2sq : Integrable (fun p : Path × Path => ‖p.2‖ ^ 2) (μ.prod μ) :=
      hnorm_sq_int.comp_snd μ
    have h12 : Integrable (fun p : Path × Path => ‖p.1‖ * ‖p.2‖) (μ.prod μ) :=
      hnorm_int.mul_prod hnorm_int
    have hbound_eq : bound = fun p =>
        B * ‖p.1‖ + B * ‖p.2‖ + B * ‖p.1‖ ^ 2 + 2 * B * (‖p.1‖ * ‖p.2‖) + B * ‖p.2‖ ^ 2 := by
      ext p; dsimp only [bound]; ring
    rw [hbound_eq]
    exact ((((h1.const_mul B).add (h2.const_mul B)).add (h1sq.const_mul B)).add
      (h12.const_mul (2 * B))).add (h2sq.const_mul B)
  have hhasDeriv : HasDerivAt F (∫ p, f' 0 p ∂(μ.prod μ)) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f') (bound := bound)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Filter.Eventually.of_forall fun θ => ?_) ?_ ?_
      (Filter.Eventually.of_forall fun p θ _ => ?_)
      hbound_int (Filter.Eventually.of_forall fun p θ _ => ?_)).2
    · exact (((ContinuousMap.evalCLM ℝ t).continuous.comp (continuous_snd.comp (rotCLM θ).continuous)).mul
        (hg.continuous.comp (continuous_fst.comp (rotCLM θ).continuous))).aestronglyMeasurable
    · refine Integrable.mono' hbound_int
        ((((ContinuousMap.evalCLM ℝ t).continuous.comp (continuous_snd.comp (rotCLM 0).continuous)).mul
          (hg.continuous.comp (continuous_fst.comp (rotCLM 0).continuous))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => ?_)
      simp only [f, rotCLM_apply, Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, one_smul,
        add_zero, zero_add, Real.norm_eq_abs, abs_mul]
      have hp2 : |p.2 t| ≤ ‖p.2‖ := ContinuousMap.norm_coe_le_norm p.2 t
      have hg0 : |g p.1| ≤ B := hgB p.1
      dsimp only [bound]
      have h1 : |p.2 t| * |g p.1| ≤ ‖p.2‖ * B := mul_le_mul hp2 hg0 (abs_nonneg _) (norm_nonneg _)
      have h2 : 0 ≤ (‖p.1‖ + ‖p.2‖) * (B * (‖p.1‖ + ‖p.2‖)) := by positivity
      nlinarith [norm_nonneg p.1, norm_nonneg p.2, hB]
    · have hcont_f' : Continuous (fun p : Path × Path => f' 0 p) := by
        have h1 : Continuous (fun p : Path × Path => -p.1 t * g p.1) :=
          (((ContinuousMap.evalCLM ℝ t).continuous.comp continuous_fst).neg).mul
            (hg.continuous.comp continuous_fst)
        have h2 : Continuous (fun p : Path × Path => p.2 t * fderiv ℝ g p.1 p.2) :=
          ((ContinuousMap.evalCLM ℝ t).continuous.comp continuous_snd).mul
            ((hg.continuous_fderiv (by norm_num)).comp continuous_fst |>.clm_apply continuous_snd)
        have heq : (fun p : Path × Path => f' 0 p) = fun p => -p.1 t * g p.1 + p.2 t * fderiv ℝ g p.1 p.2 := by
          ext p; simp [f', rotCLM_apply]
        rw [heq]
        exact h1.add h2
      exact hcont_f'.aestronglyMeasurable
    · -- ‖f' θ p‖ ≤ bound p
      dsimp only [f', bound]
      have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      have hp1 : |p.1 t| ≤ ‖p.1‖ := ContinuousMap.norm_coe_le_norm p.1 t
      have hp2 : |p.2 t| ≤ ‖p.2‖ := ContinuousMap.norm_coe_le_norm p.2 t
      have hterm1 : ‖(-Real.cos θ * p.1 t - Real.sin θ * p.2 t) * g (rotCLM θ p).1‖ ≤
          (‖p.1‖ + ‖p.2‖) * B := by
        rw [norm_mul, Real.norm_eq_abs]
        have h1 : |-Real.cos θ * p.1 t - Real.sin θ * p.2 t| ≤ ‖p.1‖ + ‖p.2‖ := by
          calc |-Real.cos θ * p.1 t - Real.sin θ * p.2 t|
              ≤ |-Real.cos θ * p.1 t| + |Real.sin θ * p.2 t| := abs_sub _ _
            _ = |Real.cos θ| * |p.1 t| + |Real.sin θ| * |p.2 t| := by rw [abs_mul, abs_neg, abs_mul]
            _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
                nlinarith [abs_nonneg (p.1 t), abs_nonneg (p.2 t), norm_nonneg p.1, norm_nonneg p.2]
            _ = ‖p.1‖ + ‖p.2‖ := by ring
        exact mul_le_mul h1 (hgB _) (norm_nonneg _) (by positivity)
      have hterm2 : ‖(rotCLM θ p).2 t * fderiv ℝ g (rotCLM θ p).1 ((-Real.sin θ) • p.1 + Real.cos θ • p.2)‖ ≤
          (‖p.1‖ + ‖p.2‖) * (B * (‖p.1‖ + ‖p.2‖)) := by
        rw [norm_mul]
        have h1 : ‖(rotCLM θ p).2 t‖ ≤ ‖p.1‖ + ‖p.2‖ := by
          simp only [rotCLM_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            smul_eq_mul, Real.norm_eq_abs]
          calc |-Real.sin θ * p.1 t + Real.cos θ * p.2 t|
              ≤ |-Real.sin θ * p.1 t| + |Real.cos θ * p.2 t| := abs_add_le _ _
            _ = |Real.sin θ| * |p.1 t| + |Real.cos θ| * |p.2 t| := by rw [abs_mul, abs_neg, abs_mul]
            _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
                nlinarith [abs_nonneg (p.1 t), abs_nonneg (p.2 t), norm_nonneg p.1, norm_nonneg p.2]
            _ = ‖p.1‖ + ‖p.2‖ := by ring
        have h2 : ‖fderiv ℝ g (rotCLM θ p).1 ((-Real.sin θ) • p.1 + Real.cos θ • p.2)‖ ≤
            B * (‖p.1‖ + ‖p.2‖) := by
          calc ‖fderiv ℝ g (rotCLM θ p).1 ((-Real.sin θ) • p.1 + Real.cos θ • p.2)‖
              ≤ ‖fderiv ℝ g (rotCLM θ p).1‖ * ‖(-Real.sin θ) • p.1 + Real.cos θ • p.2‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ B * (‖p.1‖ + ‖p.2‖) := by
                refine mul_le_mul (hDB _) ?_ (norm_nonneg _) hB
                calc ‖(-Real.sin θ) • p.1 + Real.cos θ • p.2‖
                    ≤ ‖(-Real.sin θ) • p.1‖ + ‖Real.cos θ • p.2‖ := norm_add_le _ _
                  _ = |Real.sin θ| * ‖p.1‖ + |Real.cos θ| * ‖p.2‖ := by
                      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs]
                  _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
                      nlinarith [norm_nonneg p.1, norm_nonneg p.2]
                  _ = ‖p.1‖ + ‖p.2‖ := by ring
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    · -- HasDerivAt (fun θ => f θ p) (f' θ p) θ
      have h1 : HasDerivAt (fun θ => (rotCLM θ p).2 t) (-Real.cos θ * p.1 t - Real.sin θ * p.2 t) θ := by
        have heq : (fun θ => (rotCLM θ p).2 t) = fun θ => -Real.sin θ * p.1 t + Real.cos θ * p.2 t := by
          ext θ; simp [rotCLM_apply]
        rw [heq]
        have hd1 : HasDerivAt (fun θ => -Real.sin θ * p.1 t) (-Real.cos θ * p.1 t) θ :=
          (Real.hasDerivAt_sin θ).neg.mul_const (p.1 t)
        have hd2 : HasDerivAt (fun θ => Real.cos θ * p.2 t) (-Real.sin θ * p.2 t) θ :=
          (Real.hasDerivAt_cos θ).mul_const (p.2 t)
        simpa [sub_eq_add_neg] using hd1.fun_add hd2
      have h2 : HasDerivAt (fun θ => (rotCLM θ p).1) ((-Real.sin θ) • p.1 + Real.cos θ • p.2) θ := by
        have heq : (fun θ => (rotCLM θ p).1) = fun θ => Real.cos θ • p.1 + Real.sin θ • p.2 := by
          ext θ; simp [rotCLM_apply]
        rw [heq]
        exact ((Real.hasDerivAt_cos θ).smul_const p.1).add ((Real.hasDerivAt_sin θ).smul_const p.2)
      have h3 : HasDerivAt (fun θ => g (rotCLM θ p).1)
          (fderiv ℝ g (rotCLM θ p).1 ((-Real.sin θ) • p.1 + Real.cos θ • p.2)) θ :=
        (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt θ h2
      exact h1.mul h3
  have hF'_zero : (∫ p, f' 0 p ∂(μ.prod μ)) = 0 := by
    have h0 : HasDerivAt F 0 0 := by
      have : F = fun _ => 0 := funext hF_const
      rw [this]
      exact hasDerivAt_const 0 0
    exact hhasDeriv.unique h0
  -- Step 3: Split ∫ f' 0 = -∫ x t * g x + ∫ y t * fderiv g x y = 0
  have hint_xg : Integrable (fun p : Path × Path => p.1 t * g p.1) (μ.prod μ) := by
    refine Integrable.mono' ((hnorm_int.comp_fst μ).const_mul B)
      ((((ContinuousMap.evalCLM ℝ t).continuous.comp continuous_fst).mul
        (hg.continuous.comp continuous_fst)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    have hp1 : |p.1 t| ≤ ‖p.1‖ := ContinuousMap.norm_coe_le_norm p.1 t
    have hg1 : ‖g p.1‖ ≤ B := hgB p.1
    rw [mul_comm B]
    exact mul_le_mul hp1 hg1 (norm_nonneg _) (norm_nonneg _)
  have hint_Df : Integrable (fun p : Path × Path => p.2 t * fderiv ℝ g p.1 p.2) (μ.prod μ) := by
    refine Integrable.mono' ((hnorm_sq_int.comp_snd μ).const_mul B)
      ((((ContinuousMap.evalCLM ℝ t).continuous.comp continuous_snd).mul
        (((hg.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    have hp2 : |p.2 t| ≤ ‖p.2‖ := ContinuousMap.norm_coe_le_norm p.2 t
    have hD : ‖fderiv ℝ g p.1 p.2‖ ≤ B * ‖p.2‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hDB p.1) (norm_nonneg p.2))
    calc |p.2 t| * ‖fderiv ℝ g p.1 p.2‖
        ≤ ‖p.2‖ * (B * ‖p.2‖) := mul_le_mul hp2 hD (norm_nonneg _) (norm_nonneg _)
      _ = B * ‖p.2‖ ^ 2 := by ring
  have hsplit : (∫ p, f' 0 p ∂(μ.prod μ)) =
      -(∫ p, p.1 t * g p.1 ∂(μ.prod μ)) + ∫ p, p.2 t * fderiv ℝ g p.1 p.2 ∂(μ.prod μ) := by
    have heq : (fun p : Path × Path => f' 0 p) =
        fun p => -(p.1 t * g p.1) + p.2 t * fderiv ℝ g p.1 p.2 := by
      ext p; simp [f', rotCLM_apply]
    rw [heq]
    exact (integral_add hint_xg.neg hint_Df).trans (by simp only [Pi.neg_apply, integral_neg])
  have heq1 : (∫ x, x t * g x ∂μ) = ∫ p, p.2 t * fderiv ℝ g p.1 p.2 ∂(μ.prod μ) := by
    have h1 : (∫ p, p.1 t * g p.1 ∂(μ.prod μ)) = ∫ x, x t * g x ∂μ := by
      rw [integral_prod _ hint_xg]
      simp
    linarith
  -- Step 4: Plug in hdensity and apply Fubini!
  rw [heq1]
  have hdens' : (fun p : Path × Path => p.2 t * fderiv ℝ g p.1 p.2) =
      fun p => ∫ s : I, p.2 t * (k (p.1, s) * p.2 s) := by
    ext p
    rw [hdensity p.1 p.2, ← integral_const_mul]
  rw [hdens']
  have hint_prod : Integrable (Function.uncurry fun (p : Path × Path) (s : I) =>
      p.2 t * (k (p.1, s) * p.2 s)) ((μ.prod μ).prod volume) := by
    refine Integrable.mono' (((hnorm_sq_int.comp_snd μ).const_mul B).comp_fst volume) ?_
      (Filter.Eventually.of_forall fun ⟨p, s⟩ => ?_)
    · have hcont : Continuous (fun q : (Path × Path) × I => q.1.2 t * (k (q.1.1, q.2) * q.1.2 q.2)) :=
        (((ContinuousMap.evalCLM ℝ t).continuous.comp (continuous_snd.comp continuous_fst))).mul
          ((hk.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
            (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      exact hcont.aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Real.norm_eq_abs]
      have hp2t : |p.2 t| ≤ ‖p.2‖ := ContinuousMap.norm_coe_le_norm p.2 t
      have hp2s : |p.2 s| ≤ ‖p.2‖ := ContinuousMap.norm_coe_le_norm p.2 s
      have hk1 : |k (p.1, s)| ≤ B := hkB (p.1, s)
      calc |p.2 t| * (|k (p.1, s)| * |p.2 s|)
          ≤ ‖p.2‖ * (B * ‖p.2‖) := by
            refine mul_le_mul hp2t (mul_le_mul hk1 hp2s (abs_nonneg _) hB)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
        _ = B * ‖p.2‖ ^ 2 := by ring
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  have hmul_eq : (fun p : Path × Path => p.2 t * (k (p.1, s) * p.2 s)) =
      fun p => k (p.1, s) * (p.2 t * p.2 s) := by
    ext p; ring
  rw [hmul_eq, integral_prod_mul (f := fun x : Path => k (x, s)) (g := fun y : Path => y t * y s),
    covariance_eq_integral_mul μ hcenter t s, mul_comm]
