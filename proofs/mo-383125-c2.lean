import OMAStatements.S_mo_383125_c2

/-!
Proof of `OMA.S_mo_383125_c2.main` (MathOverflow 383125).

Credits:
- Section 1 (Part (i), Rademacher specialization) adapts the proof of `OMA.S_mo_383125.main`
  first solved by @Volkopat (PR #229154) and shortened on main by @bigdegenenergy (receipt 68357).
- Sections 2-5 (Parts (ii)-(iv), general non-Gaussian two-scale Gaussian mixtures, failure of
  arbitrary-choice Kolmogorov consistency, and constructive strictly stationary Kolmogorov-consistent
  families / `IsProjectiveMeasureFamily` for every stationary autocovariance): @pankajarm.
-/

namespace OMA.S_mo_383125_c2.Proof

open OMA.S_mo_383125_c2 MeasureTheory Matrix ProbabilityTheory Classical

/-! ### Section 1: Part (i) — Rademacher surjectivity iff `n ≤ 2` -/

private noncomputable def pair {X : Type*} [MeasurableSpace X] [Neg X] (a : X) : Measure X :=
  Measure.dirac a + Measure.dirac (-a)

private lemma int_pair {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Neg X]
    (a : X) (f : X → ℝ) : (∫ x, f x ∂pair a) = f a + f (-a) := by
  rw [pair, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp

private lemma rad_int (f : ℝ → ℝ) : (∫ x, f x ∂rad) = (f 1 + f (-1)) / 2 := by
  change (∫ x, f x ∂(2⁻¹ : ENNReal) • pair (1 : ℝ)) = _
  rw [integral_smul_measure, int_pair]
  norm_num [smul_eq_mul, ENNReal.toReal_inv]
  ring

private lemma rad_moment {n : ℕ} {μ : Measure (Fin n → ℝ)} (h : μ ∈ Pn n rad) (i : Fin n)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (x i) ∂μ) = (f 1 + f (-1)) / 2 := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
    h.2 i, rad_int]

private lemma rad_corr_prod {n : ℕ} {μ : Measure (Fin n → ℝ)} (h : μ ∈ Pn n rad) (i j : Fin n) :
    corr μ i j = ∫ x, x i * x j ∂μ := by
  have m (k : Fin n) : (∫ x, x k ∂μ) = 0 := by
    simpa using rad_moment h k id measurable_id
  have q (k : Fin n) : (∫ x, x k ^ 2 ∂μ) = 1 := by
    rw [rad_moment h k (fun y => y ^ 2) (by fun_prop)]
    norm_num
  simp [corr, m, q]

private lemma rad_ae_sign {n : ℕ} {μ : Measure (Fin n → ℝ)} (h : μ ∈ Pn n rad) (i : Fin n) :
    ∀ᵐ x ∂μ, x i = 1 ∨ x i = -1 := by
  apply ae_of_ae_map (μ := μ) (p := fun y : ℝ => y = 1 ∨ y = -1)
    (measurable_pi_apply i).aemeasurable
  rw [h.2 i, rad]
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  constructor <;> rw [ae_dirac_iff (by measurability)] <;> simp

private lemma rad_triple_bound {n : ℕ} {μ : Measure (Fin n → ℝ)} (h : μ ∈ Pn n rad)
    (i j k : Fin n) :
    -1 ≤ corr μ i j + corr μ i k + corr μ j k := by
  have := h.1
  have hi (a b : Fin n) : Integrable (fun x : Fin n → ℝ => x a * x b) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [rad_ae_sign h a, rad_ae_sign h b] with x ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  have hh : ∀ᵐ x ∂μ, (-1 : ℝ) ≤ x i * x j + x i * x k + x j * x k := by
    filter_upwards [rad_ae_sign h i, rad_ae_sign h j, rad_ae_sign h k] with x ha hb hc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      norm_num [ha, hb, hc]
  have := integral_mono_ae (integrable_const (-1 : ℝ))
    ((hi i j).add (hi i k) |>.add (hi j k)) hh
  simpa [rad_corr_prod h, integral_add, hi, (hi i j).add (hi i k)] using this

private lemma rad_fail_large (n : ℕ) (hn : 3 ≤ n) :
    ¬ (∀ R : Matrix (Fin n) (Fin n) ℝ, IsCorrMatrix R → ∃ μ ∈ Pn n rad, corr μ = R) := by
  let A : Matrix (Fin 2) (Fin n) ℝ := fun i j =>
    if i = 0 then (if j.val = 0 then 1 else -1 / 2)
    else if j.val = 0 then 0 else if j.val = 1 then Real.sqrt 3 / 2 else -Real.sqrt 3 / 2
  let R := Aᴴ * A
  have hs : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hR (p q : Fin n) : R p q = A 0 p * A 0 q + A 1 p * A 1 q := by
    change (Aᴴ * A) p q = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp
  have hd : IsCorrMatrix R := by
    refine ⟨posSemidef_conjTranspose_mul_self A, fun j => ?_⟩
    rw [hR]
    by_cases h0 : j.val = 0 <;> by_cases h1 : j.val = 1 <;> simp [A, h0, h1] <;> nlinarith
  intro h
  obtain ⟨μ, hm, he⟩ := h R hd
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hb := rad_triple_bound hm i j k
  rw [he] at hb
  simp only [hR] at hb
  norm_num [A, i, j, k] at hb
  nlinarith

private lemma pair_map {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (h : a i = 1 ∨ a i = -1) :
    (pair a).map (fun x => x i) = pair (1 : ℝ) := by
  rw [pair, Measure.map_add _ _ (measurable_pi_apply i), Measure.map_dirac, Measure.map_dirac]
  rcases h with h | h <;> simp [pair, h, add_comm]

private noncomputable def radMix {n : ℕ} (a b : Fin n → ℝ) (r : ℝ) : Measure (Fin n → ℝ) :=
  ENNReal.ofReal ((1 + r) / 4) • pair a + ENNReal.ofReal ((1 - r) / 4) • pair b

private lemma rad_weights (r : ℝ) (hr : -1 ≤ r ∧ r ≤ 1) :
    ENNReal.ofReal ((1 + r) / 4) + ENNReal.ofReal ((1 - r) / 4) = 2⁻¹ := by
  rw [← ENNReal.ofReal_add (by linarith [hr.1]) (by linarith [hr.2])]
  have : (1 + r) / 4 + (1 - r) / 4 = (2 : ℝ)⁻¹ := by ring
  rw [this, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private lemma radMix_mem {n : ℕ} (a b : Fin n → ℝ) (r : ℝ) (hr : -1 ≤ r ∧ r ≤ 1)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1) :
    radMix a b r ∈ Pn n rad := by
  refine ⟨⟨?_⟩, fun i => ?_⟩
  · simp [radMix, pair]
    calc
      _ = (ENNReal.ofReal ((1 + r) / 4) + ENNReal.ofReal ((1 - r) / 4)) +
          (ENNReal.ofReal ((1 + r) / 4) + ENNReal.ofReal ((1 - r) / 4)) := by ac_rfl
      _ = 1 := by rw [rad_weights r hr]; exact ENNReal.inv_two_add_inv_two
  · rw [radMix, Measure.map_add _ _ (measurable_pi_apply i), Measure.map_smul,
      Measure.map_smul, pair_map a i (ha i), pair_map b i (hb i), ← add_smul, rad_weights r hr]
    rfl

private lemma int_radMix {n : ℕ} (a b : Fin n → ℝ) (r : ℝ) (hr : -1 ≤ r ∧ r ≤ 1)
    (f : (Fin n → ℝ) → ℝ) :
    (∫ x, f x ∂radMix a b r) =
      (1 + r) / 4 * (f a + f (-a)) + (1 - r) / 4 * (f b + f (-b)) := by
  have h (c : Fin n → ℝ) : Integrable f (pair c) :=
    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  rw [radMix, integral_add_measure ((h a).smul_measure (by simp)) ((h b).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, int_pair, int_pair]
  rw [ENNReal.toReal_ofReal (by linarith [hr.1]), ENNReal.toReal_ofReal (by linarith [hr.2])]
  rfl

private lemma rad_small_one (R : Matrix (Fin 1) (Fin 1) ℝ) (hR : IsCorrMatrix R) :
    ∃ μ ∈ Pn 1 rad, corr μ = R := by
  let a : Fin 1 → ℝ := fun _ => 1
  have hr : (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := by norm_num
  have hm := radMix_mem a a 0 hr (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
  refine ⟨_, hm, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  rw [rad_corr_prod hm, int_radMix a a 0 hr, hR.2]
  norm_num [a]

private lemma rad_small_two (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : IsCorrMatrix R) :
    ∃ μ ∈ Pn 2 rad, corr μ = R := by
  have hs : R 1 0 = R 0 1 := by simpa using hR.1.1.apply 0 1
  have hp := hR.1.dotProduct_mulVec_nonneg (![1, 1] : Fin 2 → ℝ)
  have hn := hR.1.dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℝ)
  simp [dotProduct, mulVec, Fin.sum_univ_two, hR.2, hs] at hp hn
  have hr : -1 ≤ R 0 1 ∧ R 0 1 ≤ 1 := by constructor <;> linarith
  let a : Fin 2 → ℝ := ![1, 1]
  let b : Fin 2 → ℝ := ![1, -1]
  have hm := radMix_mem a b (R 0 1) hr (by intro i; fin_cases i <;> simp [a])
    (by intro i; fin_cases i <;> simp [b])
  refine ⟨_, hm, ?_⟩
  ext i j
  rw [rad_corr_prod hm, int_radMix a b (R 0 1) hr]
  fin_cases i <;> fin_cases j <;> simp [a, b, hR.2, hs] <;> ring

private theorem part1_rademacher :
    ∀ n : ℕ, 0 < n →
      ((∀ R : Matrix (Fin n) (Fin n) ℝ, IsCorrMatrix R → ∃ μ ∈ Pn n rad, corr μ = R) ↔
        n ≤ 2) := by
  intro n hn
  constructor
  · intro h
    by_contra h'
    exact rad_fail_large n (by omega) h
  · intro h
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl
    · exact rad_small_one
    · exact rad_small_two

/-! ### Section 2: Centered multivariate Gaussian measures on `ι → ℝ` -/

private noncomputable def mvGauss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map WithLp.ofLp

private lemma measurable_ofLp {ι : Type*} [Fintype ι] :
    Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
  (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)).measurable

private lemma mvGauss_isProb {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    IsProbabilityMeasure (mvGauss S) :=
  Measure.isProbabilityMeasure_map measurable_ofLp.aemeasurable

private lemma mvGauss_map_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    (mvGauss S).map (fun x => x i) = gaussianReal 0 (S i i).toNNReal := by
  rw [mvGauss, Measure.map_map (measurable_pi_apply i) measurable_ofLp]
  exact (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS).map_eq

private lemma mvGauss_memLp_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    MemLp (fun x : ι → ℝ => x i) 2 (mvGauss S) := by
  have h1 : MemLp (id : ℝ → ℝ) 2 ((mvGauss S).map (fun x => x i)) := by
    rw [mvGauss_map_eval hS i]
    exact IsGaussian.memLp_two_id
  exact (memLp_map_measure_iff h1.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp h1

private lemma mvGauss_integrable_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    Integrable (fun x : ι → ℝ => x i) (mvGauss S) := by
  have : IsProbabilityMeasure (mvGauss S) := mvGauss_isProb S
  exact (mvGauss_memLp_eval hS i).integrable one_le_two

private lemma mvGauss_integrable_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    Integrable (fun x : ι → ℝ => x i * x j) (mvGauss S) :=
  (mvGauss_memLp_eval hS i).integrable_mul (mvGauss_memLp_eval hS j)

private lemma mvGauss_integrable_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    Integrable (fun x : ι → ℝ => x i ^ 2) (mvGauss S) :=
  (mvGauss_memLp_eval hS i).integrable_sq

private lemma mvGauss_integral_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    (∫ x, x i ∂mvGauss S) = 0 := by
  have h := integral_map (μ := mvGauss S) (φ := fun x : ι → ℝ => x i) (f := fun y : ℝ => y)
    (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
  rw [mvGauss_map_eval hS i, integral_id_gaussianReal] at h
  exact h.symm

private lemma mvGauss_integral_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    (∫ x, x i * x j ∂mvGauss S) = S i j := by
  have : IsProbabilityMeasure (mvGauss S) := mvGauss_isProb S
  have hcov_eucl : covariance (fun x : EuclideanSpace ℝ ι => x i)
      (fun x : EuclideanSpace ℝ ι => x j) (multivariateGaussian 0 S) = S i j :=
    covariance_eval_multivariateGaussian hS i j
  have hcov_pi : covariance (fun x : ι → ℝ => x i) (fun x : ι → ℝ => x j) (mvGauss S) = S i j := by
    rw [mvGauss, covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable measurable_ofLp.aemeasurable]
    exact hcov_eucl
  rw [covariance_eq_sub (mvGauss_memLp_eval hS i) (mvGauss_memLp_eval hS j)] at hcov_pi
  rw [mvGauss_integral_eval hS i, mvGauss_integral_eval hS j] at hcov_pi
  simpa using hcov_pi

private lemma mvGauss_integral_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    (∫ x, x i ^ 2 ∂mvGauss S) = S i i := by
  simpa [sq] using mvGauss_integral_mul hS i i

private noncomputable def pullCLM {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun k => x (f k))
      map_add' := fun x y => by ext k; rfl
      map_smul' := fun c x => by ext k; rfl }

private lemma mvGauss_map_comp {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (f : κ → ι) :
    (mvGauss S).map (fun x k => x (f k)) = mvGauss (S.submatrix f f) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := pullCLM f
  have hL_gauss : (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map L =
      multivariateGaussian (0 : EuclideanSpace ℝ κ) (S.submatrix f f) := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
        integral_id_multivariateGaussian, map_zero]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun κ ℝ).toBasis fun i j => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
      have hbasis (k : κ) : (fun u : EuclideanSpace ℝ κ =>
          inner ℝ ((EuclideanSpace.basisFun κ ℝ).toBasis k) u) ∘ L =
          fun u : EuclideanSpace ℝ ι => u (f k) := by
        ext u
        simp [L, pullCLM, PiLp.inner_apply]
      rw [hbasis i, hbasis j, covariance_eval_multivariateGaussian hS (f i) (f j),
        covarianceBilin_multivariateGaussian (hS.submatrix f)]
      simp
  rw [mvGauss, mvGauss, Measure.map_map (by fun_prop) measurable_ofLp, ← hL_gauss,
    Measure.map_map measurable_ofLp L.continuous.measurable]
  rfl

/-! ### Section 3: Non-Gaussian two-scale Gaussian mixtures & Part (ii) -/

private lemma ofReal_weights_add (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
  rw [← ENNReal.ofReal_add (le_of_lt hp0) (by linarith)]
  simp

private lemma twoScaleMix_isProb (p : ℝ) (v₁ v₂ : NNReal) (hp0 : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (twoScaleMix p v₁ v₂) := by
  refine ⟨?_⟩
  simp only [twoScaleMix, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact ofReal_weights_add p hp0 hp1

private lemma twoScaleMix_integrable_sq (p : ℝ) (v₁ v₂ : NNReal) :
    Integrable (fun x : ℝ => x ^ 2) (twoScaleMix p v₁ v₂) := by
  have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v₁) :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 v₁)).integrable_sq
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v₂) :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 v₂)).integrable_sq
  exact (h1.smul_measure ENNReal.ofReal_ne_top).add_measure (h2.smul_measure ENNReal.ofReal_ne_top)

private lemma charFun_twoScaleMix (p : ℝ) (v₁ v₂ : NNReal) (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    charFun (twoScaleMix p v₁ v₂) t =
      (p : ℂ) * Complex.exp (-(v₁ : ℂ) * (t : ℂ) ^ 2 / 2) +
        ((1 - p : ℝ) : ℂ) * Complex.exp (-(v₂ : ℂ) * (t : ℂ) ^ 2 / 2) := by
  have hi (v : NNReal) : Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (gaussianReal 0 v) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with x
    have hre : ((t : ℂ) * (x : ℂ) * Complex.I).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [charFun_apply_real, twoScaleMix,
    integral_add_measure ((hi v₁).smul_measure ENNReal.ofReal_ne_top)
      ((hi v₂).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure]
  have hcf (v : NNReal) : (∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 v) =
      Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2) := by
    rw [← charFun_apply_real, charFun_gaussianReal]
    simp [neg_div, neg_mul]
  rw [hcf v₁, hcf v₂, ENNReal.toReal_ofReal (le_of_lt hp0),
    ENNReal.toReal_ofReal (by linarith)]
  simp [Complex.real_smul]

private lemma twoScaleMix_not_gaussian (p : ℝ) (v₁ v₂ : NNReal)
    (hp0 : 0 < p) (hp1 : p < 1) (hvne : v₁ ≠ v₂) :
    ∀ (m : ℝ) (v : NNReal), twoScaleMix p v₁ v₂ ≠ gaussianReal m v := by
  intro m v heq
  have hnorm : ∀ t : ℝ,
      p * Real.exp (-(v₁ : ℝ) * t ^ 2 / 2) + (1 - p) * Real.exp (-(v₂ : ℝ) * t ^ 2 / 2) =
        Real.exp (-(v : ℝ) * t ^ 2 / 2) := by
    intro t
    have hcf := congrArg (fun μ => ‖charFun μ t‖) heq
    rw [charFun_twoScaleMix p v₁ v₂ hp0 hp1 t, charFun_gaussianReal] at hcf
    have hR : ‖Complex.exp ((t : ℂ) * (m : ℂ) * Complex.I - (v : ℂ) * (t : ℂ) ^ 2 / 2)‖ =
        Real.exp (-(v : ℝ) * t ^ 2 / 2) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        sq, neg_mul, neg_div]
    have hL_val : (p : ℂ) * Complex.exp (-(v₁ : ℂ) * (t : ℂ) ^ 2 / 2) +
        ((1 - p : ℝ) : ℂ) * Complex.exp (-(v₂ : ℂ) * (t : ℂ) ^ 2 / 2) =
        ((p * Real.exp (-(v₁ : ℝ) * t ^ 2 / 2) + (1 - p) * Real.exp (-(v₂ : ℝ) * t ^ 2 / 2) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
    have hpos : 0 ≤ p * Real.exp (-(v₁ : ℝ) * t ^ 2 / 2) +
        (1 - p) * Real.exp (-(v₂ : ℝ) * t ^ 2 / 2) := by positivity
    rw [hL_val, hR, Complex.norm_real, Real.norm_of_nonneg hpos] at hcf
    exact hcf
  let a : ℝ := Real.exp (-(v₁ : ℝ) / 2)
  let b : ℝ := Real.exp (-(v₂ : ℝ) / 2)
  let u : ℝ := Real.exp (-(v : ℝ) / 2)
  have h1 : p * a + (1 - p) * b = u := by
    have := hnorm 1
    simpa [a, b, u] using this
  have h2 : p * a ^ 2 + (1 - p) * b ^ 2 = u ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h := hnorm (Real.sqrt 2)
    rw [hsq2] at h
    have hexp (c : ℝ) : Real.exp (-c * 2 / 2) = (Real.exp (-c / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp (v₁ : ℝ), hexp (v₂ : ℝ), hexp (v : ℝ)] at h
    exact h
  have hab : a ≠ b := by
    intro h
    have h' := Real.exp_injective h
    have hv_eq : (v₁ : ℝ) = (v₂ : ℝ) := by linarith
    exact hvne (NNReal.coe_injective hv_eq)
  have hdiff : (a - b) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  have hvar : p * (1 - p) * (a - b) ^ 2 =
      (p * a ^ 2 + (1 - p) * b ^ 2) - (p * a + (1 - p) * b) ^ 2 := by ring
  have hzero : p * (1 - p) * (a - b) ^ 2 = 0 := by rw [hvar, h1, h2, sub_self]
  have hpos : 0 < p * (1 - p) * (a - b) ^ 2 := mul_pos (mul_pos hp0 (by linarith)) hdiff
  linarith

private noncomputable def twoScaleMixMV {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (v₁ v₂ : NNReal) (R : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  ENNReal.ofReal p • mvGauss ((v₁ : ℝ) • R) +
    ENNReal.ofReal (1 - p) • mvGauss ((v₂ : ℝ) • R)

private lemma twoScaleMixMV_isProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (v₁ v₂ : NNReal) (hp0 : 0 < p) (hp1 : p < 1) (R : Matrix ι ι ℝ) :
    IsProbabilityMeasure (twoScaleMixMV p v₁ v₂ R) := by
  have := mvGauss_isProb ((v₁ : ℝ) • R)
  have := mvGauss_isProb ((v₂ : ℝ) • R)
  refine ⟨?_⟩
  simp only [twoScaleMixMV, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact ofReal_weights_add p hp0 hp1

private lemma twoScaleMixMV_map_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (v₁ v₂ : NNReal) {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (i : ι) (hRii : R i i = 1) :
    (twoScaleMixMV p v₁ v₂ R).map (fun x => x i) = twoScaleMix p v₁ v₂ := by
  have hS1 : ((v₁ : ℝ) • R).PosSemidef := hR.smul (NNReal.coe_nonneg v₁)
  have hS2 : ((v₂ : ℝ) • R).PosSemidef := hR.smul (NNReal.coe_nonneg v₂)
  rw [twoScaleMixMV, Measure.map_add _ _ (measurable_pi_apply i), Measure.map_smul,
    Measure.map_smul, mvGauss_map_eval hS1 i, mvGauss_map_eval hS2 i]
  have hv1 : (((v₁ : ℝ) • R) i i).toNNReal = v₁ := by
    simp [Matrix.smul_apply, hRii]
  have hv2 : (((v₂ : ℝ) • R) i i).toNNReal = v₂ := by
    simp [Matrix.smul_apply, hRii]
  rw [hv1, hv2]
  rfl

private lemma twoScaleMixMV_integral_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (v₁ v₂ : NNReal)
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (i : ι) :
    (∫ x, x i ∂twoScaleMixMV p v₁ v₂ R) = 0 := by
  have hS1 : ((v₁ : ℝ) • R).PosSemidef := hR.smul (NNReal.coe_nonneg v₁)
  have hS2 : ((v₂ : ℝ) • R).PosSemidef := hR.smul (NNReal.coe_nonneg v₂)
  rw [twoScaleMixMV,
    integral_add_measure ((mvGauss_integrable_eval hS1 i).smul_measure ENNReal.ofReal_ne_top)
      ((mvGauss_integrable_eval hS2 i).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    mvGauss_integral_eval hS1 i, mvGauss_integral_eval hS2 i]
  simp

private lemma twoScaleMixMV_integral_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (v₁ v₂ : NNReal) (hp0 : 0 < p) (hp1 : p < 1)
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (i j : ι) :
    (∫ x, x i * x j ∂twoScaleMixMV p v₁ v₂ R) = (p * (v₁ : ℝ) + (1 - p) * (v₂ : ℝ)) * R i j := by
  have hS1 : ((v₁ : ℝ) • R).PosSemidef := hR.smul (NNReal.coe_nonneg v₁)
  have hS2 : ((v₂ : ℝ) • R).PosSemidef := hR.smul (NNReal.coe_nonneg v₂)
  rw [twoScaleMixMV,
    integral_add_measure ((mvGauss_integrable_mul hS1 i j).smul_measure ENNReal.ofReal_ne_top)
      ((mvGauss_integrable_mul hS2 i j).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    mvGauss_integral_mul hS1 i j, mvGauss_integral_mul hS2 i j,
    ENNReal.toReal_ofReal (le_of_lt hp0), ENNReal.toReal_ofReal (by linarith)]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

private lemma twoScaleMixMV_corr_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (v₁ v₂ : NNReal) (hp0 : 0 < p) (hp1 : p < 1) (hv1 : 0 < v₁) (hv2 : 0 < v₂)
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (hRdiag : ∀ i, R i i = 1) (i j : ι) :
    (∫ x, x i * x j ∂twoScaleMixMV p v₁ v₂ R -
        (∫ x, x i ∂twoScaleMixMV p v₁ v₂ R) * ∫ x, x j ∂twoScaleMixMV p v₁ v₂ R) /
      Real.sqrt ((∫ x, x i ^ 2 ∂twoScaleMixMV p v₁ v₂ R -
          (∫ x, x i ∂twoScaleMixMV p v₁ v₂ R) ^ 2) *
        (∫ x, x j ^ 2 ∂twoScaleMixMV p v₁ v₂ R -
          (∫ x, x j ∂twoScaleMixMV p v₁ v₂ R) ^ 2)) = R i j := by
  have hm := twoScaleMixMV_integral_eval p v₁ v₂ hR
  have hmul := twoScaleMixMV_integral_mul p v₁ v₂ hp0 hp1 hR
  have hsq (k : ι) : (∫ x, x k ^ 2 ∂twoScaleMixMV p v₁ v₂ R) =
      p * (v₁ : ℝ) + (1 - p) * (v₂ : ℝ) := by
    have := hmul k k
    rw [hRdiag k, mul_one] at this
    simpa [sq] using this
  have hVpos : 0 < p * (v₁ : ℝ) + (1 - p) * (v₂ : ℝ) := by
    have hv1' : (0 : ℝ) < (v₁ : ℝ) := hv1
    have hv2' : (0 : ℝ) < (v₂ : ℝ) := hv2
    nlinarith
  rw [hm i, hm j, hmul i j, hsq i, hsq j]
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Real.sqrt_mul_self (le_of_lt hVpos), mul_div_cancel_left₀ _ (ne_of_gt hVpos)]

private lemma twoScaleMixMV_map_comp {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (p : ℝ) (v₁ v₂ : NNReal) {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (f : κ → ι) :
    (twoScaleMixMV p v₁ v₂ R).map (fun x k => x (f k)) =
      twoScaleMixMV p v₁ v₂ (R.submatrix f f) := by
  have hS1 : ((v₁ : ℝ) • R).PosSemidef := hR.smul (NNReal.coe_nonneg v₁)
  have hS2 : ((v₂ : ℝ) • R).PosSemidef := hR.smul (NNReal.coe_nonneg v₂)
  rw [twoScaleMixMV, Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul,
    mvGauss_map_comp hS1 f, mvGauss_map_comp hS2 f]
  rfl

private theorem part2_non_gaussian_surjective :
    ∀ (p : ℝ) (v₁ v₂ : NNReal), 0 < p → p < 1 → 0 < v₁ → 0 < v₂ → v₁ ≠ v₂ →
      let lam := twoScaleMix p v₁ v₂
      IsProbabilityMeasure lam ∧
      Integrable (fun x : ℝ => x ^ 2) lam ∧
      (∀ (m : ℝ) (v : NNReal), lam ≠ gaussianReal m v) ∧
      (∀ n : ℕ, 0 < n → ∀ R : Matrix (Fin n) (Fin n) ℝ, IsCorrMatrix R →
        ∃ μ ∈ Pn n lam, corr μ = R) := by
  intro p v₁ v₂ hp0 hp1 hv1 hv2 hvne
  refine ⟨twoScaleMix_isProb p v₁ v₂ hp0 hp1,
    twoScaleMix_integrable_sq p v₁ v₂,
    twoScaleMix_not_gaussian p v₁ v₂ hp0 hp1 hvne,
    fun n _ R hR => ?_⟩
  refine ⟨twoScaleMixMV p v₁ v₂ R,
    ⟨twoScaleMixMV_isProb p v₁ v₂ hp0 hp1 R,
      fun i => twoScaleMixMV_map_eval p v₁ v₂ hR.1 i (hR.2 i)⟩, ?_⟩
  ext i j
  exact twoScaleMixMV_corr_entry p v₁ v₂ hp0 hp1 hv1 hv2 hR.1 hR.2 i j

/-! ### Section 4: Part (iii) — Arbitrary choices are NOT necessarily Kolmogorov-consistent -/

private def gammaWN (k : ℤ) : ℝ := if k = 0 then 1 else 0

private lemma isStationaryAutocov_wn : IsStationaryAutocov gammaWN := by
  refine ⟨by simp [gammaWN], fun n t => ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, gammaWN]
    split_ifs with h1 h2
    · rfl
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · rfl
  · change 0 ≤ ∑ i : Fin n, x i * ∑ j : Fin n, (if t i - t j = 0 then (1 : ℝ) else 0) * x j
    have hsum :
        (∑ i : Fin n, x i * ∑ j : Fin n, (if t i - t j = 0 then (1 : ℝ) else 0) * x j) =
          ∑ a ∈ Finset.univ.image t, (∑ i ∈ Finset.univ.filter (fun i => t i = a), x i) ^ 2 := by
      have hL :
          (∑ i : Fin n, x i * ∑ j : Fin n, (if t i - t j = 0 then (1 : ℝ) else 0) * x j) =
            ∑ i : Fin n, ∑ j : Fin n, if t i = t j then x i * x j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : t i = t j
        · simp [h]
        · have hsub : t i - t j ≠ 0 := sub_ne_zero.mpr h
          simp [h, hsub]
      have hR :
          (∑ a ∈ Finset.univ.image t, (∑ i ∈ Finset.univ.filter (fun i => t i = a), x i) ^ 2) =
            ∑ i : Fin n, ∑ j : Fin n, if t i = t j then x i * x j else 0 := by
        have hexp : ∀ a : ℤ,
            (∑ i ∈ Finset.univ.filter (fun i => t i = a), x i) ^ 2 =
              ∑ i : Fin n, ∑ j : Fin n, if t i = a ∧ t j = a then x i * x j else 0 := by
          intro a
          rw [sq, Finset.sum_mul]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hi
          · rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp_all
          · symm
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [hi]
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : t i = t j
        · rw [if_pos hij, Finset.sum_eq_single (t i)]
          · simp [hij]
          · intro a _ hne
            rw [if_neg]
            rintro ⟨h1, _⟩
            exact hne h1.symm
          · intro hnot
            exact absurd (Finset.mem_image_of_mem t (Finset.mem_univ i)) hnot
        · rw [if_neg hij]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact hij (h1.trans h2.symm)
      rw [hL, hR]
    rw [hsum]
    exact Finset.sum_nonneg fun a _ => sq_nonneg _

private lemma isCorrMatrix_corrOfAutocov {γ : ℤ → ℝ} (hγ : IsStationaryAutocov γ)
    {n : ℕ} (t : Fin n → ℤ) : IsCorrMatrix (corrOfAutocov γ t) := by
  refine ⟨?_, fun i => by simp [corrOfAutocov, div_self (ne_of_gt hγ.1)]⟩
  have hsmul : corrOfAutocov γ t = (γ 0)⁻¹ • Matrix.of fun i j => γ (t i - t j) := by
    ext i j
    simp [corrOfAutocov, div_eq_inv_mul]
  rw [hsmul]
  exact (hγ.2 n t).smul (inv_nonneg.mpr (le_of_lt hγ.1))

private lemma gaussianReal_neg_map (v : NNReal) :
    (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
  have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) (-1 : ℝ)
  simpa using h

private lemma twoScaleMix_neg_map (p : ℝ) (v₁ v₂ : NNReal) :
    (twoScaleMix p v₁ v₂).map (fun x : ℝ => -x) = twoScaleMix p v₁ v₂ := by
  rw [twoScaleMix, Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul,
    gaussianReal_neg_map v₁, gaussianReal_neg_map v₂]

private noncomputable def diagMix (lam : Measure ℝ) : Measure (Fin 2 → ℝ) :=
  (2⁻¹ : ENNReal) • lam.map (fun x : ℝ => ![x, x]) +
    (2⁻¹ : ENNReal) • lam.map (fun x : ℝ => ![x, -x])

private lemma diagMix_mem (lam : Measure ℝ) [IsProbabilityMeasure lam]
    (hsym : lam.map (fun x : ℝ => -x) = lam) :
    diagMix lam ∈ Pn 2 lam := by
  have hm1 : Measurable (fun x : ℝ => (![x, x] : Fin 2 → ℝ)) := by
    refine measurable_pi_lambda _ fun i => ?_; fin_cases i <;> fun_prop
  have hm2 : Measurable (fun x : ℝ => (![x, -x] : Fin 2 → ℝ)) := by
    refine measurable_pi_lambda _ fun i => ?_; fin_cases i <;> fun_prop
  refine ⟨⟨?_⟩, fun i => ?_⟩
  · have : IsProbabilityMeasure (lam.map (fun x : ℝ => ![x, x])) :=
      Measure.isProbabilityMeasure_map hm1.aemeasurable
    have : IsProbabilityMeasure (lam.map (fun x : ℝ => ![x, -x])) :=
      Measure.isProbabilityMeasure_map hm2.aemeasurable
    simp only [diagMix, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two
  · rw [diagMix, Measure.map_add _ _ (measurable_pi_apply i), Measure.map_smul, Measure.map_smul,
      Measure.map_map (measurable_pi_apply i) hm1, Measure.map_map (measurable_pi_apply i) hm2]
    fin_cases i
    · change (2⁻¹ : ENNReal) • lam.map id + (2⁻¹ : ENNReal) • lam.map id = lam
      rw [Measure.map_id, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
    · change (2⁻¹ : ENNReal) • lam.map id + (2⁻¹ : ENNReal) • lam.map (fun x => -x) = lam
      rw [Measure.map_id, hsym, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

private lemma diagMix_corr (lam : Measure ℝ) [IsProbabilityMeasure lam]
    (hsym : lam.map (fun x : ℝ => -x) = lam)
    (hint2 : Integrable (fun x : ℝ => x ^ 2) lam)
    (hmean : (∫ x, x ∂lam) = 0)
    (hvar_pos : 0 < ∫ x, x ^ 2 ∂lam) :
    corr (diagMix lam) = corrOfAutocov gammaWN ![0, 1] := by
  have hm1 : Measurable (fun x : ℝ => (![x, x] : Fin 2 → ℝ)) := by
    refine measurable_pi_lambda _ fun i => ?_; fin_cases i <;> fun_prop
  have hm2 : Measurable (fun x : ℝ => (![x, -x] : Fin 2 → ℝ)) := by
    refine measurable_pi_lambda _ fun i => ?_; fin_cases i <;> fun_prop
  have hmem := diagMix_mem lam hsym
  have hmean_i (i : Fin 2) : (∫ x, x i ∂diagMix lam) = 0 := by
    have h := integral_map (μ := diagMix lam) (φ := fun x : Fin 2 → ℝ => x i) (f := fun y : ℝ => y)
      (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
    rw [hmem.2 i, hmean] at h
    exact h.symm
  have hsq_i (i : Fin 2) : (∫ x, x i ^ 2 ∂diagMix lam) = ∫ y, y ^ 2 ∂lam := by
    have h := integral_map (μ := diagMix lam) (φ := fun x : Fin 2 → ℝ => x i)
      (f := fun y : ℝ => y ^ 2)
      (measurable_pi_apply i).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
    rw [hmem.2 i] at h
    exact h.symm
  have hcross : (∫ x, x 0 * x 1 ∂diagMix lam) = 0 := by
    have hi1 : Integrable (fun x : Fin 2 → ℝ => x 0 * x 1) (lam.map (fun x : ℝ => ![x, x])) := by
      rw [integrable_map_measure (by fun_prop) hm1.aemeasurable]
      have heq1 : ((fun x : Fin 2 → ℝ => x 0 * x 1) ∘ fun x : ℝ => ![x, x]) = fun x => x ^ 2 := by
        ext x; simp [sq]
      rw [heq1]
      exact hint2
    have hi2 : Integrable (fun x : Fin 2 → ℝ => x 0 * x 1) (lam.map (fun x : ℝ => ![x, -x])) := by
      rw [integrable_map_measure (by fun_prop) hm2.aemeasurable]
      have heq2 : ((fun x : Fin 2 → ℝ => x 0 * x 1) ∘ fun x : ℝ => ![x, -x]) = fun x => -(x ^ 2) := by
        ext x; simp [sq]
      rw [heq2]
      exact hint2.neg
    rw [diagMix,
      integral_add_measure (hi1.smul_measure (by simp)) (hi2.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure,
      integral_map hm1.aemeasurable (by fun_prop),
      integral_map hm2.aemeasurable (by fun_prop)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg,
      integral_neg, smul_eq_mul]
    ring
  have hcross' : (∫ x, x 1 * x 0 ∂diagMix lam) = 0 := by
    simpa [mul_comm] using hcross
  ext i j
  rw [corr, hmean_i i, hmean_i j, hsq_i i, hsq_i j]
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Real.sqrt_mul_self (le_of_lt hvar_pos)]
  fin_cases i <;> fin_cases j
  · change (∫ x, x 0 * x 0 ∂diagMix lam) / (∫ y, y ^ 2 ∂lam) = corrOfAutocov gammaWN ![0, 1] 0 0
    have : (∫ x, x 0 * x 0 ∂diagMix lam) = ∫ y, y ^ 2 ∂lam := by
      simpa [sq] using hsq_i 0
    rw [this, div_self (ne_of_gt hvar_pos)]
    simp [corrOfAutocov, gammaWN]
  · change (∫ x, x 0 * x 1 ∂diagMix lam) / (∫ y, y ^ 2 ∂lam) = corrOfAutocov gammaWN ![0, 1] 0 1
    rw [hcross, zero_div]
    simp [corrOfAutocov, gammaWN]
  · change (∫ x, x 1 * x 0 ∂diagMix lam) / (∫ y, y ^ 2 ∂lam) = corrOfAutocov gammaWN ![0, 1] 1 0
    rw [hcross', zero_div]
    simp [corrOfAutocov, gammaWN]
  · change (∫ x, x 1 * x 1 ∂diagMix lam) / (∫ y, y ^ 2 ∂lam) = corrOfAutocov gammaWN ![0, 1] 1 1
    have : (∫ x, x 1 * x 1 ∂diagMix lam) = ∫ y, y ^ 2 ∂lam := by
      simpa [sq] using hsq_i 1
    rw [this, div_self (ne_of_gt hvar_pos)]
    simp [corrOfAutocov, gammaWN]

private def diagSet : Set (Fin 2 → ℝ) := {x | x 0 = x 1 ∨ x 0 = -x 1}

private lemma measurableSet_diagSet : MeasurableSet diagSet := by
  have h1 : MeasurableSet {x : Fin 2 → ℝ | x 0 = x 1} :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  have h2 : MeasurableSet {x : Fin 2 → ℝ | x 0 = -x 1} :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1).neg
  exact h1.union h2

private lemma diagMix_diagSet (lam : Measure ℝ) [IsProbabilityMeasure lam] :
    diagMix lam diagSet = 1 := by
  have hm1 : Measurable (fun x : ℝ => (![x, x] : Fin 2 → ℝ)) := by
    refine measurable_pi_lambda _ fun i => ?_; fin_cases i <;> fun_prop
  have hm2 : Measurable (fun x : ℝ => (![x, -x] : Fin 2 → ℝ)) := by
    refine measurable_pi_lambda _ fun i => ?_; fin_cases i <;> fun_prop
  have hpre1 : (fun x : ℝ => (![x, x] : Fin 2 → ℝ)) ⁻¹' diagSet = Set.univ := by
    ext x; simp [diagSet]
  have hpre2 : (fun x : ℝ => (![x, -x] : Fin 2 → ℝ)) ⁻¹' diagSet = Set.univ := by
    ext x; simp [diagSet]
  rw [diagMix, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Measure.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply hm1 measurableSet_diagSet, Measure.map_apply hm2 measurableSet_diagSet,
    hpre1, hpre2, measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma mvGauss_diagSet_zero (v : NNReal) (hv : 0 < v) :
    mvGauss ((v : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) diagSet = 0 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (v : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  change mvGauss S diagSet = 0
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (NNReal.coe_nonneg v)
  have hzero_lin : ∀ (c : ℝ), c = 1 ∨ c = -1 →
      mvGauss S {x : Fin 2 → ℝ | x 0 + c * x 1 = 0} = 0 := by
    intro c hc
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x => x 0 + c * x 1
          map_add' := fun x y => by simp; ring
          map_smul' := fun r x => by simp; ring }
    have hmap := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) L
    have hvar : variance (⇑L) (multivariateGaussian 0 S) = 2 * (v : ℝ) := by
      have hL_eq : (⇑L : EuclideanSpace ℝ (Fin 2) → ℝ) =
          fun x => inner ℝ (WithLp.toLp 2 (![1, c] : Fin 2 → ℝ)) x := by
        ext x
        simp [L, PiLp.inner_apply, Fin.sum_univ_two]
        ring
      rw [← covariance_self L.continuous.measurable.aemeasurable, hL_eq,
        ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hS]
      have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
      simp [S, dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith
    have hvar_pos : (0 : NNReal) < (2 * (v : ℝ)).toNNReal := by
      rw [Real.lt_toNNReal_iff_coe_lt]
      have hv' : (0 : ℝ) < (v : ℝ) := hv
      simp only [NNReal.coe_zero]
      linarith
    have hsing : gaussianReal (∫ x, L x ∂multivariateGaussian 0 S)
        (variance (⇑L) (multivariateGaussian 0 S)).toNNReal ({0} : Set ℝ) = 0 := by
      rw [hvar]
      exact gaussianReal_absolutelyContinuous _ (ne_of_gt hvar_pos) (measure_singleton 0)
    have hpre : {x : Fin 2 → ℝ | x 0 + c * x 1 = 0} = (fun x : Fin 2 → ℝ => x 0 + c * x 1) ⁻¹' {0} := rfl
    rw [hpre, mvGauss, Measure.map_apply measurable_ofLp (by measurability)]
    have hpre2 : WithLp.ofLp ⁻¹' ((fun x : Fin 2 → ℝ => x 0 + c * x 1) ⁻¹' {0}) = L ⁻¹' {0} := rfl
    rw [hpre2, ← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0), hmap]
    exact hsing
  have hsub : diagSet ⊆ {x : Fin 2 → ℝ | x 0 + (-1) * x 1 = 0} ∪
      {x : Fin 2 → ℝ | x 0 + 1 * x 1 = 0} := by
    intro x hx
    rcases hx with hx | hx
    · left; change x 0 + (-1) * x 1 = 0; linarith
    · right; change x 0 + 1 * x 1 = 0; linarith
  have hle := (measure_mono (μ := mvGauss S) hsub).trans (measure_union_le _ _)
  rw [hzero_lin (-1) (Or.inr rfl), hzero_lin 1 (Or.inl rfl), add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma corrOfAutocov_wn_01 :
    corrOfAutocov gammaWN ![0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corrOfAutocov, gammaWN]

private theorem part3_non_consistent_choice :
    ∀ (lam : Measure ℝ),
      (lam = gaussianReal 0 1 ∨
        ∃ (p : ℝ) (v₁ v₂ : NNReal), 0 < p ∧ p < 1 ∧ 0 < v₁ ∧ 0 < v₂ ∧ v₁ ≠ v₂ ∧
          lam = twoScaleMix p v₁ v₂) →
      ∃ (γ : ℤ → ℝ) (μ : ∀ (n : ℕ), (Fin n → ℤ) → Measure (Fin n → ℝ)),
        IsStationaryAutocov γ ∧
        (∀ (n : ℕ), 0 < n → ∀ (t : Fin n → ℤ),
          μ n t ∈ Pn n lam ∧ corr (μ n t) = corrOfAutocov γ t) ∧
        (μ 3 ![0, 1, 2]).map (fun x : Fin 3 → ℝ => ![x 0, x 1]) ≠ μ 2 ![0, 1] := by
  intro lam hlam
  refine ⟨gammaWN, ?_⟩
  rcases hlam with rfl | ⟨p, v₁, v₂, hp0, hp1, hv1, hv2, _, rfl⟩
  · -- Case 1: `lam = gaussianReal 0 1`
    let μBase : ∀ (n : ℕ), (Fin n → ℤ) → Measure (Fin n → ℝ) :=
      fun _ t => mvGauss (corrOfAutocov gammaWN t)
    let μ : ∀ (n : ℕ), (Fin n → ℤ) → Measure (Fin n → ℝ) := fun n =>
      match n with
      | 2 => fun t => if t = ![0, 1] then diagMix (gaussianReal 0 1) else μBase 2 t
      | n => μBase n
    refine ⟨μ, isStationaryAutocov_wn, ?_, ?_⟩
    · intro n _ t
      have hR := isCorrMatrix_corrOfAutocov isStationaryAutocov_wn t
      have hbase : μBase n t ∈ Pn n (gaussianReal 0 1) ∧ corr (μBase n t) = corrOfAutocov gammaWN t := by
        refine ⟨⟨mvGauss_isProb _, fun i => ?_⟩, ?_⟩
        · rw [mvGauss_map_eval hR.1 i, hR.2 i]; simp
        · ext i j
          rw [corr, mvGauss_integral_eval hR.1 i, mvGauss_integral_eval hR.1 j,
            mvGauss_integral_mul hR.1 i j, mvGauss_integral_sq hR.1 i, mvGauss_integral_sq hR.1 j,
            hR.2 i, hR.2 j]
          simp
      cases n with
      | zero => exact hbase
      | succ k =>
        cases k with
        | zero => exact hbase
        | succ m =>
          cases m with
          | zero =>
            by_cases ht : t = ![0, 1]
            · subst ht
              have hμt : μ 2 ![0, 1] = diagMix (gaussianReal 0 1) := by
                change (if (![0, 1] : Fin 2 → ℤ) = ![0, 1] then _ else _) = _
                rw [if_pos rfl]
              rw [hμt]
              have hvar : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := by
                have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
                rw [variance_eq_sub IsGaussian.memLp_two_id] at hv
                simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hv
                simpa using hv
              exact ⟨diagMix_mem (gaussianReal 0 1) (gaussianReal_neg_map 1),
                diagMix_corr (gaussianReal 0 1) (gaussianReal_neg_map 1)
                  (IsGaussian.memLp_two_id).integrable_sq
                  integral_id_gaussianReal (by rw [hvar]; norm_num)⟩
            · have hμt : μ 2 t = μBase 2 t := by
                change (if t = ![0, 1] then _ else _) = _
                rw [if_neg ht]
              rw [hμt]
              exact hbase
          | succ _ => exact hbase
    · intro heq
      have hmap : (μ 3 ![0, 1, 2]).map (fun x : Fin 3 → ℝ => ![x 0, x 1]) =
          mvGauss (((1 : NNReal) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        let f : Fin 2 → Fin 3 := ![0, 1]
        have hf_eq : (fun x : Fin 3 → ℝ => ![x 0, x 1]) = fun x k => x (f k) := by
          ext x k; fin_cases k <;> rfl
        have hR3 := isCorrMatrix_corrOfAutocov isStationaryAutocov_wn (![0, 1, 2] : Fin 3 → ℤ)
        change (mvGauss (corrOfAutocov gammaWN ![0, 1, 2])).map (fun x : Fin 3 → ℝ => ![x 0, x 1]) = _
        rw [hf_eq, mvGauss_map_comp hR3.1 f]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [f, corrOfAutocov, gammaWN]
      have h2 : μ 2 ![0, 1] = diagMix (gaussianReal 0 1) := by
        change (if (![0, 1] : Fin 2 → ℤ) = ![0, 1] then _ else _) = _
        rw [if_pos rfl]
      rw [hmap, h2] at heq
      have hD := congrArg (fun ν : Measure (Fin 2 → ℝ) => ν diagSet) heq
      rw [mvGauss_diagSet_zero 1 (by norm_num), diagMix_diagSet (gaussianReal 0 1)] at hD
      exact zero_ne_one hD
  · -- Case 2: `lam = twoScaleMix p v₁ v₂`
    let lam := twoScaleMix p v₁ v₂
    have : IsProbabilityMeasure lam := twoScaleMix_isProb p v₁ v₂ hp0 hp1
    let μBase : ∀ (n : ℕ), (Fin n → ℤ) → Measure (Fin n → ℝ) :=
      fun _ t => twoScaleMixMV p v₁ v₂ (corrOfAutocov gammaWN t)
    let μ : ∀ (n : ℕ), (Fin n → ℤ) → Measure (Fin n → ℝ) := fun n =>
      match n with
      | 2 => fun t => if t = ![0, 1] then diagMix lam else μBase 2 t
      | n => μBase n
    refine ⟨μ, isStationaryAutocov_wn, ?_, ?_⟩
    · intro n _ t
      have hR := isCorrMatrix_corrOfAutocov isStationaryAutocov_wn t
      have hbase : μBase n t ∈ Pn n lam ∧ corr (μBase n t) = corrOfAutocov gammaWN t := by
        refine ⟨⟨twoScaleMixMV_isProb p v₁ v₂ hp0 hp1 _,
          fun i => twoScaleMixMV_map_eval p v₁ v₂ hR.1 i (hR.2 i)⟩, ?_⟩
        ext i j
        exact twoScaleMixMV_corr_entry p v₁ v₂ hp0 hp1 hv1 hv2 hR.1 hR.2 i j
      cases n with
      | zero => exact hbase
      | succ k =>
        cases k with
        | zero => exact hbase
        | succ m =>
          cases m with
          | zero =>
            by_cases ht : t = ![0, 1]
            · subst ht
              have hμt : μ 2 ![0, 1] = diagMix lam := by
                change (if (![0, 1] : Fin 2 → ℤ) = ![0, 1] then _ else _) = _
                rw [if_pos rfl]
              rw [hμt]
              have hint2 : Integrable (fun x : ℝ => x ^ 2) lam := twoScaleMix_integrable_sq p v₁ v₂
              have hmean : (∫ x, x ∂lam) = 0 := by
                dsimp only [lam]
                rw [twoScaleMix,
                  integral_add_measure
                    (IsGaussian.integrable_id.smul_measure ENNReal.ofReal_ne_top)
                    (IsGaussian.integrable_id.smul_measure ENNReal.ofReal_ne_top),
                  integral_smul_measure, integral_smul_measure,
                  integral_id_gaussianReal, integral_id_gaussianReal]
                simp
              have hvar_eq : (∫ x, x ^ 2 ∂lam) = p * (v₁ : ℝ) + (1 - p) * (v₂ : ℝ) := by
                have hsq (v : NNReal) : (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
                  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
                  rw [variance_eq_sub IsGaussian.memLp_two_id] at hv
                  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hv
                  simpa using hv
                have hsq_int (v : NNReal) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
                  (IsGaussian.memLp_two_id (μ := gaussianReal 0 v)).integrable_sq
                dsimp only [lam]
                rw [twoScaleMix,
                  integral_add_measure
                    ((hsq_int v₁).smul_measure ENNReal.ofReal_ne_top)
                    ((hsq_int v₂).smul_measure ENNReal.ofReal_ne_top),
                  integral_smul_measure, integral_smul_measure, hsq v₁, hsq v₂,
                  ENNReal.toReal_ofReal (le_of_lt hp0), ENNReal.toReal_ofReal (by linarith)]
                simp [smul_eq_mul]
              have hvar_pos : 0 < ∫ x, x ^ 2 ∂lam := by
                rw [hvar_eq]
                have hv1' : (0 : ℝ) < (v₁ : ℝ) := hv1
                have hv2' : (0 : ℝ) < (v₂ : ℝ) := hv2
                nlinarith
              exact ⟨diagMix_mem lam (twoScaleMix_neg_map p v₁ v₂),
                diagMix_corr lam (twoScaleMix_neg_map p v₁ v₂) hint2 hmean hvar_pos⟩
            · have hμt : μ 2 t = μBase 2 t := by
                change (if t = ![0, 1] then _ else _) = _
                rw [if_neg ht]
              rw [hμt]
              exact hbase
          | succ _ => exact hbase
    · intro heq
      have hmap : (μ 3 ![0, 1, 2]).map (fun x : Fin 3 → ℝ => ![x 0, x 1]) =
          twoScaleMixMV p v₁ v₂ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        let f : Fin 2 → Fin 3 := ![0, 1]
        have hf_eq : (fun x : Fin 3 → ℝ => ![x 0, x 1]) = fun x k => x (f k) := by
          ext x k; fin_cases k <;> rfl
        have hR3 := isCorrMatrix_corrOfAutocov isStationaryAutocov_wn (![0, 1, 2] : Fin 3 → ℤ)
        change (twoScaleMixMV p v₁ v₂ (corrOfAutocov gammaWN ![0, 1, 2])).map
          (fun x : Fin 3 → ℝ => ![x 0, x 1]) = _
        rw [hf_eq, twoScaleMixMV_map_comp p v₁ v₂ hR3.1 f]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [f, corrOfAutocov, gammaWN]
      have h2 : μ 2 ![0, 1] = diagMix lam := by
        change (if (![0, 1] : Fin 2 → ℤ) = ![0, 1] then _ else _) = _
        rw [if_pos rfl]
      rw [hmap, h2] at heq
      have hD := congrArg (fun ν : Measure (Fin 2 → ℝ) => ν diagSet) heq
      have hmix_zero : twoScaleMixMV p v₁ v₂ (1 : Matrix (Fin 2) (Fin 2) ℝ) diagSet = 0 := by
        simp only [twoScaleMixMV, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply,
          smul_eq_mul, mvGauss_diagSet_zero v₁ hv1, mvGauss_diagSet_zero v₂ hv2, mul_zero, add_zero]
      rw [hmix_zero, diagMix_diagSet lam] at hD
      exact zero_ne_one hD

/-! ### Section 5: Part (iv) — Constructive Kolmogorov-consistent strictly stationary families -/

private lemma finset_corr_posSemidef {γ : ℤ → ℝ} (hγ : IsStationaryAutocov γ) (J : Finset ℤ) :
    (Matrix.of fun i j : J => γ (i.1 - j.1) / γ 0).PosSemidef := by
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let t : Fin (Fintype.card J) → ℤ := fun k => (e.symm k).1
  have hR := (isCorrMatrix_corrOfAutocov hγ t).1
  have hsub : (Matrix.of fun i j : J => γ (i.1 - j.1) / γ 0) =
      (corrOfAutocov γ t).submatrix e e := by
    ext i j
    simp [corrOfAutocov, t]
  rw [hsub]
  exact hR.submatrix e

private theorem part4_consistent_non_gaussian_family :
    ∀ (p : ℝ) (v₁ v₂ : NNReal), 0 < p → p < 1 → 0 < v₁ → 0 < v₂ → v₁ ≠ v₂ →
      ∀ (γ : ℤ → ℝ), IsStationaryAutocov γ →
        let lam := twoScaleMix p v₁ v₂
        (∃ μ : ∀ (n : ℕ), (Fin n → ℤ) → Measure (Fin n → ℝ),
          (∀ (n : ℕ), 0 < n → ∀ (t : Fin n → ℤ),
            μ n t ∈ Pn n lam ∧ corr (μ n t) = corrOfAutocov γ t) ∧
          (∀ {m n : ℕ} (t : Fin n → ℤ) (f : Fin m → Fin n),
            (μ n t).map (fun x i => x (f i)) = μ m (t ∘ f)) ∧
          (∀ (n : ℕ) (t : Fin n → ℤ) (h : ℤ),
            μ n (fun i => t i + h) = μ n t)) ∧
        (∃ P : ∀ J : Finset ℤ, Measure (∀ _ : J, ℝ),
          IsProjectiveMeasureFamily (α := fun _ : ℤ => ℝ) P ∧
          (∀ J : Finset ℤ, IsProbabilityMeasure (P J)) ∧
          (∀ (J : Finset ℤ) (i : J), (P J).map (fun x => x i) = lam) ∧
          (∀ (J : Finset ℤ) (i j : J),
            (∫ x, x i * x j ∂P J - (∫ x, x i ∂P J) * ∫ x, x j ∂P J) /
              Real.sqrt ((∫ x, x i ^ 2 ∂P J - (∫ x, x i ∂P J) ^ 2) *
                (∫ x, x j ^ 2 ∂P J - (∫ x, x j ∂P J) ^ 2)) =
              γ (i.1 - j.1) / γ 0)) := by
  intro p v₁ v₂ hp0 hp1 hv1 hv2 _ γ hγ
  constructor
  · -- Part (iv-a): tuple-indexed family
    refine ⟨fun _ t => twoScaleMixMV p v₁ v₂ (corrOfAutocov γ t), ?_, ?_, ?_⟩
    · intro n _ t
      have hR := isCorrMatrix_corrOfAutocov hγ t
      refine ⟨⟨twoScaleMixMV_isProb p v₁ v₂ hp0 hp1 _,
        fun i => twoScaleMixMV_map_eval p v₁ v₂ hR.1 i (hR.2 i)⟩, ?_⟩
      ext i j
      exact twoScaleMixMV_corr_entry p v₁ v₂ hp0 hp1 hv1 hv2 hR.1 hR.2 i j
    · intro m n t f
      have hR := isCorrMatrix_corrOfAutocov hγ t
      rw [twoScaleMixMV_map_comp p v₁ v₂ hR.1 f]
      rfl
    · intro n t h
      have hshift : corrOfAutocov γ (fun i => t i + h) = corrOfAutocov γ t := by
        ext i j
        simp [corrOfAutocov]
      dsimp only
      rw [hshift]
  · -- Part (iv-b): Mathlib `IsProjectiveMeasureFamily` on `Finset ℤ`
    let P : ∀ J : Finset ℤ, Measure (∀ _ : J, ℝ) :=
      fun J => twoScaleMixMV p v₁ v₂ (Matrix.of fun i j : J => γ (i.1 - j.1) / γ 0)
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · intro I J hJI
      have hI := finset_corr_posSemidef hγ I
      let incl : J → I := fun j => ⟨j.1, hJI j.2⟩
      change P J = (twoScaleMixMV p v₁ v₂ (Matrix.of fun i j : I => γ (i.1 - j.1) / γ 0)).map
        (fun x j => x (incl j))
      rw [twoScaleMixMV_map_comp p v₁ v₂ hI incl]
      rfl
    · intro J
      exact twoScaleMixMV_isProb p v₁ v₂ hp0 hp1 _
    · intro J i
      have hJ := finset_corr_posSemidef hγ J
      exact twoScaleMixMV_map_eval p v₁ v₂ hJ i (by simp [div_self (ne_of_gt hγ.1)])
    · intro J i j
      have hJ := finset_corr_posSemidef hγ J
      have hJdiag : ∀ k : J, (Matrix.of fun a b : J => γ (a.1 - b.1) / γ 0) k k = 1 :=
        fun k => by simp [div_self (ne_of_gt hγ.1)]
      exact twoScaleMixMV_corr_entry p v₁ v₂ hp0 hp1 hv1 hv2 hJ hJdiag i j

end OMA.S_mo_383125_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_383125_c2.main :=
  ⟨OMA.S_mo_383125_c2.Proof.part1_rademacher,
   OMA.S_mo_383125_c2.Proof.part2_non_gaussian_surjective,
   OMA.S_mo_383125_c2.Proof.part3_non_consistent_choice,
   OMA.S_mo_383125_c2.Proof.part4_consistent_non_gaussian_family⟩
