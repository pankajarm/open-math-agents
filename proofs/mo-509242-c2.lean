import OMAStatements.S_mo_509242_c2
import Mathlib

namespace W6P509242

open OMA.S_mo_509242_c2
open MeasureTheory
open scoped FourierTransform SchwartzMap ENNReal NNReal

open Filter Topology

section
variable {d : ℕ}

noncomputable def sg (r a : ℝ) (ξ : (EuclideanSpace ℝ (Fin d))) : ℝ := (a ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (r / 2)

lemma fs (k : (EuclideanSpace ℝ (Fin d)) → ℂ) {l : ℝ} (hl : 0 < l) (x : (EuclideanSpace ℝ (Fin d))) :
    𝓕⁻ (fun ξ : (EuclideanSpace ℝ (Fin d)) => k (l⁻¹ • ξ)) x = (((l ^ d : ℝ)) : ℂ) * 𝓕⁻ k (l • x) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  have h := Measure.integral_comp_inv_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun η : (EuclideanSpace ℝ (Fin d)) => Complex.exp ((↑(2 * Real.pi * inner ℝ η (l • x)) * Complex.I)) • k η) l
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [hf, abs_of_pos (by positivity)] at h
  rw [← Complex.real_smul, ← h]
  congr 1; ext ξ
  congr 4
  rw [inner_smul_left, inner_smul_right]
  simp
  field_simp

lemma ns (F : (EuclideanSpace ℝ (Fin d)) → ℂ) (hF : Continuous F) {l : ℝ} (hl : 0 < l) (p : ℝ≥0∞) :
    eLpNorm (fun x => F (l • x)) p volume =
      ENNReal.ofReal (l ^ (-(d * (1 / p).toReal))) * eLpNorm F p volume := by
  have h1 := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hl.ne'
  have h2 := eLpNorm_map_measure (p := p) (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (f := fun x : (EuclideanSpace ℝ (Fin d)) => l • x)
    (g := F) hF.aestronglyMeasurable (by fun_prop)
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [h1, hf, abs_of_pos (by positivity), eLpNorm_smul_measure_of_ne_zero
    (by simpa using pow_pos hl d)] at h2
  change eLpNorm (F ∘ fun x => l • x) p volume = _
  rw [← h2, smul_eq_mul, ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_neg hl.le, ← Real.rpow_mul hl.le]
  congr 1; ring

lemma sg_bd (r : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ ξ : (EuclideanSpace ℝ (Fin d)), 1 ≤ ‖ξ‖ → ‖ξ‖ ≤ 3 →
    sg r a ξ ≤ M := by
  have hpi := Real.pi_pos
  refine ⟨((2 * Real.pi) ^ 2) ^ (r / 2) + (1 + (2 * Real.pi * 3) ^ 2) ^ (r / 2), by positivity, ?_⟩
  intro a ha ξ h1 h3
  have e1 : (2 * Real.pi) ^ 2 ≤ a ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2 := by
    have : 2 * Real.pi ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith
    nlinarith [pow_le_pow_left₀ (by positivity) this 2, sq_nonneg a]
  have e2 : a ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2 ≤ 1 + (2 * Real.pi * 3) ^ 2 := by
    have : 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi * 3 := by nlinarith
    have h4 := pow_le_pow_left₀ (by positivity) this 2
    have h5 := pow_le_pow_left₀ ha.1 ha.2 2
    linarith
  unfold sg
  rcases le_total 0 r with hr | hr
  · refine (Real.rpow_le_rpow (by positivity) e2 (by linarith)).trans ?_
    have : 0 ≤ ((2 * Real.pi) ^ 2) ^ (r / 2) := by positivity
    linarith
  · refine (Real.rpow_le_rpow_of_nonpos (by positivity) e1 (by linarith)).trans ?_
    have : 0 ≤ (1 + (2 * Real.pi * 3) ^ 2) ^ (r / 2) := by positivity
    linarith

lemma sg_scale (r : ℝ) {l : ℝ} (hl : 0 < l) (ξ : (EuclideanSpace ℝ (Fin d))) :
    sg r 1 ξ = l ^ r * sg r l⁻¹ (l⁻¹ • ξ) := by
  unfold sg
  have : (1 : ℝ) ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2
      = l ^ 2 * (l⁻¹ ^ 2 + (2 * Real.pi * ‖l⁻¹ • ξ‖) ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl)]; field_simp
  rw [this, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; congr 1; push_cast; ring

lemma sg_smooth (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ξ : (EuclideanSpace ℝ (Fin d)) => sg r 1 ξ) := by
  have h : (fun ξ : (EuclideanSpace ℝ (Fin d)) => sg r 1 ξ) = fun ξ : (EuclideanSpace ℝ (Fin d)) => (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (r / 2) := by
    ext ξ; unfold sg; congr 1; ring
  rw [h]
  refine ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))) (fun x => ?_)
  positivity

theorem nec (hd : 1 ≤ d) (s t : ℝ) (p q : ℝ≥0∞) (hq : 1 ≤ q) (h : EmbeddingEstimate d s t p q) :
    t - d * (1 / q).toReal ≤ s - d * (1 / p).toReal := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := h
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ : (EuclideanSpace ℝ (Fin d)), ‖ξ‖ = 2 :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ 2, by simp⟩
  let b : ContDiffBump ξ₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hbsupp : ∀ ξ, b ξ ≠ 0 → 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 := by
    intro ξ hξ
    have h1 : ξ ∈ Function.support b := hξ
    rw [b.support_eq, Metric.mem_ball, dist_eq_norm] at h1
    change ‖ξ - ξ₀‖ < 1 at h1
    have h2 := norm_sub_norm_le ξ₀ ξ
    have h3 := norm_sub_norm_le ξ ξ₀
    rw [norm_sub_rev] at h2
    constructor <;> linarith
  set r := t - s with hr
  let k : ℝ → (EuclideanSpace ℝ (Fin d)) → ℂ := fun a ξ => ((sg r a ξ * b ξ : ℝ) : ℂ)
  obtain ⟨M, hM0, hM⟩ := sg_bd (d := d) r
  have hsg0 : ∀ a (ξ : (EuclideanSpace ℝ (Fin d))), 0 ≤ sg r a ξ := fun a ξ => by unfold sg; positivity
  have hkm : ∀ a, AEStronglyMeasurable (k a) volume := by
    intro a
    have h1 : Measurable fun ξ : (EuclideanSpace ℝ (Fin d)) => sg r a ξ := by unfold sg; fun_prop
    have h2 : Measurable fun ξ : (EuclideanSpace ℝ (Fin d)) => b ξ := b.continuous.measurable
    exact (Complex.measurable_ofReal.comp (h1.mul h2)).aestronglyMeasurable
  have hbi : Integrable (fun ξ : (EuclideanSpace ℝ (Fin d)) => b ξ) volume := b.integrable
  have hkb : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ ξ, ‖k a ξ‖ ≤ M * b ξ := by
    intro a ha ξ
    simp only [k, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (hsg0 a ξ) b.nonneg)]
    by_cases h0 : b ξ = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hM a ha ξ (hbsupp ξ h0).1 (hbsupp ξ h0).2) b.nonneg
  have hki : ∀ a ∈ Set.Icc (0 : ℝ) 1, Integrable (k a) volume := fun a ha =>
    (hbi.const_mul M).mono' (hkm a) (Eventually.of_forall (hkb a ha))
  have hcont : ∀ g : (EuclideanSpace ℝ (Fin d)) → ℂ, Integrable g volume → Continuous (𝓕⁻ g) := by
    intro g hg
    have h1 : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar continuous_inner hg
    have h2 : 𝓕⁻ g = fun x => 𝓕 g (-x) := by ext x; rw [Real.fourierInv_eq_fourier_neg]
    rw [h2]; exact h1.comp continuous_neg
  let β : (EuclideanSpace ℝ (Fin d)) → ℂ := fun ξ => (b ξ : ℂ)
  have hβc : HasCompactSupport β := b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hβs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β := Complex.ofRealCLM.contDiff.comp b.contDiff
  let βS : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ) := hβc.toSchwartzMap hβs
  have hN : eLpNorm (𝓕⁻ β) p volume ≠ ⊤ := by
    have h1 := ((𝓕⁻ βS).memLp p (volume : Measure (EuclideanSpace ℝ (Fin d)))).2.ne
    have h2 : ((𝓕⁻ βS : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) : (EuclideanSpace ℝ (Fin d)) → ℂ) = 𝓕⁻ β := by rw [SchwartzMap.fourierInv_coe]; rfl
    rwa [h2] at h1
  -- the estimate for the test function at scale l
  have key : ∀ l : ℝ, 0 < l → l⁻¹ ∈ Set.Icc (0 : ℝ) 1 → eLpNorm (𝓕⁻ (k l⁻¹)) q volume ≤
      ENNReal.ofReal (l ^ (-(r - d * (1 / q).toReal + d * (1 / p).toReal))) *
        (C * eLpNorm (𝓕⁻ β) p volume) := by
    intro l hl hl1
    let u : (EuclideanSpace ℝ (Fin d)) → ℂ := fun ξ => ((sg (-s) 1 ξ : ℝ) : ℂ) * β (l⁻¹ • ξ)
    have huc : HasCompactSupport u := by
      have : HasCompactSupport fun ξ : (EuclideanSpace ℝ (Fin d)) => β (l⁻¹ • ξ) := hβc.comp_smul (inv_pos.2 hl).ne'
      exact this.mul_left
    have hus : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u :=
      (Complex.ofRealCLM.contDiff.comp (sg_smooth (-s))).mul (hβs.comp (contDiff_const_smul _))
    let uS : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ) := huc.toSchwartzMap hus
    have hf := hC (𝓕⁻ uS)
    have hft : 𝓕 ((𝓕⁻ uS : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) : (EuclideanSpace ℝ (Fin d)) → ℂ) = u := by
      rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]; rfl
    have hsgm : ∀ (x : ℝ) (ξ : (EuclideanSpace ℝ (Fin d))), sg x 1 ξ * sg (-s) 1 ξ = sg (x - s) 1 ξ := by
      intro x ξ
      unfold sg
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hb : ∀ x : ℝ, bessel x ((𝓕⁻ uS : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) : (EuclideanSpace ℝ (Fin d)) → ℂ) =
        𝓕⁻ (fun ξ => ((sg (x - s) 1 ξ : ℝ) : ℂ) * β (l⁻¹ • ξ)) := by
      intro x
      unfold bessel
      rw [hft]
      congr 1; ext ξ
      have := hsgm x ξ
      simp only [u]
      rw [← this, ← mul_assoc]
      simp [sg]
    have hs1 : bessel s ((𝓕⁻ uS : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) : (EuclideanSpace ℝ (Fin d)) → ℂ) =
        ((l ^ d : ℝ) : ℂ) • fun x => 𝓕⁻ β (l • x) := by
      rw [hb]
      have : (fun ξ : (EuclideanSpace ℝ (Fin d)) => ((sg (s - s) 1 ξ : ℝ) : ℂ) * β (l⁻¹ • ξ)) = fun ξ => β (l⁻¹ • ξ) := by
        ext ξ; simp [sg]
      rw [this]; ext x; rw [fs β hl]; rfl
    have ht1 : bessel t ((𝓕⁻ uS : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) : (EuclideanSpace ℝ (Fin d)) → ℂ) =
        ((l ^ r * l ^ d : ℝ) : ℂ) • fun x => 𝓕⁻ (k l⁻¹) (l • x) := by
      rw [hb]
      have : (fun ξ : (EuclideanSpace ℝ (Fin d)) => ((sg (t - s) 1 ξ : ℝ) : ℂ) * β (l⁻¹ • ξ)) =
          ((l ^ r : ℝ) : ℂ) • fun ξ => k l⁻¹ (l⁻¹ • ξ) := by
        ext ξ
        simp only [k, β, Pi.smul_apply, smul_eq_mul]
        rw [← hr, sg_scale r hl]; push_cast; ring
      rw [this]; ext x
      have h3 : 𝓕⁻ (((l ^ r : ℝ) : ℂ) • fun ξ : (EuclideanSpace ℝ (Fin d)) => k l⁻¹ (l⁻¹ • ξ)) x =
          ((l ^ r : ℝ) : ℂ) * 𝓕⁻ (fun ξ : (EuclideanSpace ℝ (Fin d)) => k l⁻¹ (l⁻¹ • ξ)) x := by
        rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul]
        congr 1; ext ξ; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h3, fs (k l⁻¹) hl]
      simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hs1, ht1, eLpNorm_const_smul, eLpNorm_const_smul, ns _ (hcont _ (hki _ hl1)) hl,
      ns (𝓕⁻ β) (hcont β hbi.ofReal) hl] at hf
    have n1 : ‖((l ^ r * l ^ d : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (l ^ (r + d)) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Real.rpow_add hl, Real.rpow_natCast]
    have n2 : ‖((l ^ d : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (l ^ (d : ℝ)) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Real.rpow_natCast]
    rw [n1, n2] at hf
    have hm := mul_le_mul_right hf
      (ENNReal.ofReal (l ^ (-(r + d - d * (1 / q).toReal))))
    have c1 : ENNReal.ofReal (l ^ (-(r + d - d * (1 / q).toReal))) * (ENNReal.ofReal (l ^ (r + d)) *
        (ENNReal.ofReal (l ^ (-(d * (1 / q).toReal))) * eLpNorm (𝓕⁻ (k l⁻¹)) q volume))
        = eLpNorm (𝓕⁻ (k l⁻¹)) q volume := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hl, ← Real.rpow_add hl]
      have : -(r + d - d * (1 / q).toReal) + (r + d) + -(d * (1 / q).toReal) = 0 := by ring
      rw [this]; simp
    have c2 : ENNReal.ofReal (l ^ (-(r + d - d * (1 / q).toReal))) *
        (C * (ENNReal.ofReal (l ^ (d : ℝ)) *
        (ENNReal.ofReal (l ^ (-(d * (1 / p).toReal))) * eLpNorm (𝓕⁻ β) p volume)))
        = ENNReal.ofReal (l ^ (-(r - d * (1 / q).toReal + d * (1 / p).toReal))) *
          (C * eLpNorm (𝓕⁻ β) p volume) := by
      have : -(r - d * (1 / q).toReal + d * (1 / p).toReal) =
        -(r + d - d * (1 / q).toReal) + d + -(d * (1 / p).toReal) := by ring
      rw [this, Real.rpow_add hl, Real.rpow_add hl, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      ring
    rw [c1, c2] at hm
    exact hm
  let l : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hl : ∀ n, 0 < l n := fun n => by positivity
  have hli : ∀ n, (l n)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨(inv_pos.2 (hl n)).le, inv_le_one_of_one_le₀ (by simp [l])⟩
  have hlinv : Tendsto (fun n => (l n)⁻¹) atTop (𝓝 0) := by
    simpa [l, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlt : Tendsto l atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n => eLpNorm (𝓕⁻ (k (l n)⁻¹)) q volume) atTop (𝓝 0) := by
    have hδ : 0 < r - d * (1 / q).toReal + d * (1 / p).toReal := by linarith
    have h1 := (tendsto_rpow_neg_atTop hδ).comp hlt
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    have h3 := ENNReal.Tendsto.mul_const (b := C * eLpNorm (𝓕⁻ β) p volume) h2
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hN))
    rw [zero_mul] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      (fun n => key (l n) (hl n) (hli n))
  have hpt : ∀ x, Tendsto (fun n => 𝓕⁻ (k (l n)⁻¹) x) atTop (𝓝 (𝓕⁻ (k 0) x)) := by
    intro x
    simp only [Real.fourierInv_eq']
    refine tendsto_integral_of_dominated_convergence (fun ξ => M * b ξ) (fun n => ?_)
      (hbi.const_mul M) (fun n => Eventually.of_forall fun ξ => ?_)
      (Eventually.of_forall fun ξ => ?_)
    · have h1 : AEStronglyMeasurable (fun v : (EuclideanSpace ℝ (Fin d)) =>
          Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I)) volume :=
        Continuous.aestronglyMeasurable (by fun_prop)
      exact h1.smul (hkm _)
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hkb _ (hli n) ξ
    · refine Tendsto.const_smul ?_ _
      by_cases h0 : b ξ = 0
      · simp only [k, h0, mul_zero]; exact tendsto_const_nhds
      have hn := (hbsupp ξ h0).1
      have hbase : (0 : ℝ) ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2 ≠ 0 := by
        have := Real.pi_pos
        positivity
      have h1 : Tendsto (fun n => sg r (l n)⁻¹ ξ) atTop (𝓝 (sg r 0 ξ)) := by
        unfold sg
        exact ((hlinv.pow 2).add_const _).rpow_const (Or.inl hbase)
      exact (Complex.continuous_ofReal.tendsto _).comp (h1.mul_const (b ξ))
  have h0i : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q) (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f := fun n => 𝓕⁻ (k (l n)⁻¹))
    (fun n => (hcont _ (hki _ (hli n))).aestronglyMeasurable) (𝓕⁻ (k 0))
    (Eventually.of_forall hpt)
  rw [hzero.liminf_eq] at hfat
  have hH := hcont _ (hki 0 h0i)
  have hz := (eLpNorm_eq_zero_iff hH.aestronglyMeasurable
    (zero_lt_one.trans_le hq).ne').1 (le_antisymm hfat zero_le)
  have hz2 : 𝓕⁻ (k 0) = fun _ => (0 : ℂ) :=
    (hH.ae_eq_iff_eq (volume : Measure (EuclideanSpace ℝ (Fin d))) continuous_const).1 hz
  have hz3 := congrFun hz2 0
  rw [Real.fourierInv_eq'] at hz3
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, k] at hz3
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hz3
  have hint : Integrable (fun ξ : (EuclideanSpace ℝ (Fin d)) => sg r 0 ξ * b ξ) volume := by
    have := (hki 0 h0i).re
    simpa [k] using this
  have hpos : 0 < ∫ ξ : (EuclideanSpace ℝ (Fin d)), sg r 0 ξ * b ξ := by
    rw [integral_pos_iff_support_of_nonneg (fun ξ => mul_nonneg (hsg0 0 ξ) b.nonneg) hint]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume ξ₀ one_pos) (measure_mono ?_)
    intro ξ hξ
    have h1 : b ξ ≠ 0 := by
      have : ξ ∈ Function.support b := by rw [b.support_eq]; exact hξ
      exact this
    have h2 := (hbsupp ξ h1).1
    have h3 : 0 < sg r 0 ξ := by
      have := Real.pi_pos
      unfold sg; positivity
    exact mul_ne_zero h3.ne' h1
  exact hpos.ne' hz3
end

end W6P509242

open W6P509242
open MeasureTheory
open scoped FourierTransform SchwartzMap ENNReal NNReal
open Filter Topology
open OMA.S_mo_509242_c2

theorem OMA.solution : type_of% @OMA.S_mo_509242_c2.main := by
  intro d s t p q hd hp hq h
  exact nec hd s t p q hq h
