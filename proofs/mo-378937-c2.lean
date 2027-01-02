import OMAStatements.S_mo_378937_c2
import Mathlib

namespace P378937
open OMA.S_mo_378937_c2 MeasureTheory Set Filter Topology

abbrev V := ℝ × ℝ

theorem normsq (z : V) : ‖z‖ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
  rw [Prod.norm_def]
  rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

theorem bd (z : V) (a : ℝ) (ha : |a| ≤ ‖z‖) : |a / (2 * Real.pi * (z.1 ^ 2 + z.2 ^ 2))| ≤ ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 := normsq z
  have h2 : 0 < z.1 ^ 2 + z.2 ^ 2 := lt_of_lt_of_le (by positivity) h1
  have h3 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h4 : z.1 ^ 2 + z.2 ^ 2 ≤ 2 * Real.pi * (z.1 ^ 2 + z.2 ^ 2) := le_mul_of_one_le_left h2.le h3
  have h5 : 0 < 2 * Real.pi * (z.1 ^ 2 + z.2 ^ 2) := lt_of_lt_of_le h2 h4
  rw [abs_div, abs_of_pos h5, div_le_iff₀ h5, inv_mul_eq_div, le_div_iff₀ h0]
  nlinarith

theorem bd1 (z : V) : |K₁ z| ≤ ‖z‖⁻¹ := bd z _ (by rw [abs_neg]; exact norm_snd_le z)
theorem bd2 (z : V) : |K₂ z| ≤ ‖z‖⁻¹ := bd z _ (norm_fst_le z)
theorem mK1 : Measurable K₁ := by unfold K₁; fun_prop
theorem mK2 : Measurable K₂ := by unfold K₂; fun_prop

noncomputable def k1 (r : ℝ) : ℝ := (Ioc (0:ℝ) 1).indicator (fun r => r⁻¹) r
noncomputable def k2 (q r : ℝ) : ℝ := (Ioi (1:ℝ)).indicator (fun r => r ^ (-q)) r

theorem dim2 : Module.finrank ℝ V - 1 = 1 := by simp [V]

theorem ik1 : Integrable (fun z : V => k1 ‖z‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure V) (f := k1), dim2]
  have : IntegrableOn ((Ioc (0:ℝ) 1).indicator fun _ => (1:ℝ)) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)).integrableOn
  refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr : (0:ℝ) < r := hr
  by_cases h : r ∈ Ioc (0:ℝ) 1
  · simp [k1, indicator_of_mem h, hr.ne']
  · simp [k1, indicator_of_notMem h]

theorem ik2 (q : ℝ) (hq : 2 < q) : Integrable (fun z : V => k2 q ‖z‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure V) (f := k2 q), dim2]
  have : IntegrableOn ((Ioi (1:ℝ)).indicator fun r => r ^ (1 - q)) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).2
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)).integrableOn
  refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr : (0:ℝ) < r := hr
  by_cases h : r ∈ Ioi (1:ℝ)
  · simp only [k2, indicator_of_mem h, pow_one, smul_eq_mul]
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  · simp [k2, indicator_of_notMem h]

theorem pw (Q q : ℝ) (hQ : Q.HolderConjugate q) (r a : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a) :
    r⁻¹ * a ≤ k1 r + a ^ Q * k1 r + k2 q r + a ^ Q := by
  have haQ : 0 ≤ a ^ Q := Real.rpow_nonneg ha Q
  have hQ1 : 1 < Q := hQ.lt
  rcases hr.eq_or_lt with rfl | hr
  · simp [k1, k2, haQ]
  by_cases h : r ≤ 1
  · have h1 : r ∈ Ioc (0:ℝ) 1 := ⟨hr, h⟩
    have h2 : r ∉ Ioi (1:ℝ) := not_lt.2 h
    simp only [k1, k2, indicator_of_mem h1, indicator_of_notMem h2]
    have h3 : a ≤ 1 + a ^ Q := by
      rcases le_total a 1 with h' | h'
      · linarith
      · have := Real.self_le_rpow_of_one_le h' hQ1.le
        linarith
    have h4 : 0 ≤ r⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  · have h1 : r ∉ Ioc (0:ℝ) 1 := fun hh => h hh.2
    have h2 : r ∈ Ioi (1:ℝ) := not_le.1 h
    simp only [k1, k2, indicator_of_mem h2, indicator_of_notMem h1]
    have h3 := Real.young_inequality_of_nonneg ha (show 0 ≤ r⁻¹ by positivity) hQ
    have h4 : a ^ Q / Q ≤ a ^ Q := div_le_self haQ hQ1.le
    have h5 : (r⁻¹) ^ q / q ≤ r ^ (-q) := by
      rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
      exact div_le_self (Real.rpow_nonneg hr.le _) hQ.symm.lt.le
    rw [mul_comm]; linarith

/-- joint integrability -/
theorem joint (K : V → ℝ) (hK : Measurable K) (hb : ∀ z, |K z| ≤ ‖z‖⁻¹) (Q : ℝ) (h1 : 1 < Q) (h2 : Q < 2)
    (ω : V → ℝ) (hω : MemLp ω (ENNReal.ofReal Q) volume) (ψ : V → ℝ) (hψ : Integrable ψ) (M : ℝ)
    (hM : ∀ x, |ψ x| ≤ M) :
    Integrable (fun p : V × V => K (p.1 - p.2) * ω p.2 * ψ p.1) (volume.prod volume) := by
  have hQ := Real.HolderConjugate.conjExponent h1
  set q := Q.conjExponent with hq
  have hq2 : 2 < q := by
    rw [hq, Real.conjExponent, lt_div_iff₀ (by linarith)]; linarith
  have hωQ : Integrable (fun y => |ω y| ^ Q) := by
    have := hω.integrable_norm_rpow (by simp; linarith) (by simp)
    simpa [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ Q)] using this
  have a1 : ∀ k : ℝ → ℝ, Integrable (fun z : V => k ‖z‖) →
      Integrable (fun p : V × V => k ‖p.1 - p.2‖ * |ψ p.1|) (volume.prod volume) := by
    intro k hk
    have := (Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hψ.abs hk
      (μ := volume) (ν := volume)).swap
    refine this.congr (Eventually.of_forall fun p => ?_)
    change |ψ p.1| * k ‖p.2 - p.1‖ = _
    rw [norm_sub_rev, mul_comm]
  have a2 : Integrable (fun p : V × V => |ω p.2| ^ Q * k1 ‖p.1 - p.2‖) (volume.prod volume) :=
    Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hωQ ik1 (μ := volume) (ν := volume)
  have a3 : Integrable (fun p : V × V => |ψ p.1| * |ω p.2| ^ Q) (volume.prod volume) := hψ.abs.mul_prod hωQ
  have a := (((a1 _ ik1).add (a2.const_mul M)).add (a1 _ (ik2 q hq2))).add a3
  refine a.mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact ((hK.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul hω.1.comp_snd).mul hψ.1.comp_fst
  · have e1 := pw Q q hQ ‖p.1 - p.2‖ |ω p.2| (norm_nonneg _) (abs_nonneg _)
    have e2 : |K (p.1 - p.2)| * |ω p.2| ≤ ‖p.1 - p.2‖⁻¹ * |ω p.2| :=
      mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
    have e3 := mul_le_mul_of_nonneg_right (e2.trans e1) (abs_nonneg (ψ p.1))
    have e4 : 0 ≤ |ω p.2| ^ Q * k1 ‖p.1 - p.2‖ := by
      refine mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ?_
      exact indicator_nonneg (fun r hr => inv_nonneg.2 hr.1.le) _
    have e5 := mul_le_mul_of_nonneg_right (hM p.1) e4
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    simp only [Pi.add_apply]
    nlinarith

theorem ball_bound (n : ℝ) (x : V) : |(Metric.ball (0:V) n).indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ Metric.ball (0:V) n
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

theorem ball_int (n : ℝ) : Integrable ((Metric.ball (0:V) n).indicator (fun _ => (1:ℝ))) :=
  (integrable_indicator_iff measurableSet_ball).2 (by simp [measure_ball_lt_top])

theorem sect (K : V → ℝ) (hK : Measurable K) (hb : ∀ z, |K z| ≤ ‖z‖⁻¹) (Q : ℝ) (h1 : 1 < Q) (h2 : Q < 2)
    (ω : V → ℝ) (hω : MemLp ω (ENNReal.ofReal Q) volume) :
    ∀ᵐ x, Integrable (fun y => K (x - y) * ω y) := by
  have : ∀ n : ℕ, ∀ᵐ x : V, x ∈ Metric.ball (0:V) n → Integrable (fun y => K (x - y) * ω y) := by
    intro n
    filter_upwards [(joint K hK hb Q h1 h2 ω hω _ (ball_int n) 1 (ball_bound n)).prod_right_ae] with x hx hxn
    simpa [indicator_of_mem hxn] using hx
  filter_upwards [ae_all_iff.2 this] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simpa using hn)

theorem locint (K : V → ℝ) (hK : Measurable K) (hb : ∀ z, |K z| ≤ ‖z‖⁻¹) (Q : ℝ) (h1 : 1 < Q) (h2 : Q < 2)
    (ω : V → ℝ) (hω : MemLp ω (ENNReal.ofReal Q) volume) :
    LocallyIntegrable (fun x => ∫ y, K (x - y) * ω y) := by
  rw [locallyIntegrable_iff]
  intro S hS
  obtain ⟨n, hn⟩ := hS.isBounded.subset_ball (0:V)
  refine IntegrableOn.mono_set ?_ hn
  rw [← integrable_indicator_iff measurableSet_ball]
  refine (joint K hK hb Q h1 h2 ω hω _ (ball_int n) 1 (ball_bound n)).integral_prod_left.congr
    (Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ Metric.ball (0:V) n
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

section kernel
variable (φ : V → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
include hφ hc

theorem target_int (u : V → V) (hu : Continuous u) :
    IntegrableOn (fun p : V => fderiv ℝ φ (p.1 * Real.cos p.2, p.1 * Real.sin p.2) (u p))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hcont : Continuous (fun p : V => fderiv ℝ φ (p.1 * Real.cos p.2, p.1 * Real.sin p.2) (u p)) :=
    ((hφ.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply hu
  obtain ⟨R, hR⟩ := (hc.fderiv (𝕜 := ℝ)).isCompact.isBounded.subset_ball (0:V)
  have h1 : IntegrableOn (fun p : V => fderiv ℝ φ (p.1 * Real.cos p.2, p.1 * Real.sin p.2) (u p))
      (Icc 0 (2 * |R|) ×ˢ Icc (-Real.pi) Real.pi) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  rintro ⟨r, t⟩ ⟨⟨hr, ht⟩, hn⟩
  have hr : 0 < r := hr
  have hr2 : 2 * |R| < r := by
    by_contra h
    exact hn ⟨⟨hr.le, not_lt.1 h⟩, ht.1.le, ht.2.le⟩
  have : (r * Real.cos t, r * Real.sin t) ∉ tsupport (fderiv ℝ φ) := by
    intro h
    have h2 := hR h
    rw [mem_ball_zero_iff] at h2
    have h3 := (norm_fst_le _).trans_lt h2
    have h4 := (norm_snd_le _).trans_lt h2
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hr] at h3 h4
    have h5 : 1 ≤ |Real.cos t| + |Real.sin t| := by
      have a := Real.cos_sq_add_sin_sq t
      rw [← sq_abs (Real.cos t), ← sq_abs (Real.sin t)] at a
      nlinarith [abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]
    have h6 := le_abs_self R
    nlinarith
  simp [image_eq_zero_of_notMem_tsupport this]

theorem polar_deriv (r t : ℝ) :
    HasDerivAt (fun r => φ (r * Real.cos t, r * Real.sin t))
      (fderiv ℝ φ (r * Real.cos t, r * Real.sin t) (Real.cos t, Real.sin t)) r ∧
    HasDerivAt (fun t => φ (r * Real.cos t, r * Real.sin t))
      (fderiv ℝ φ (r * Real.cos t, r * Real.sin t) (-(r * Real.sin t), r * Real.cos t)) t := by
  have hd := (hφ.differentiable one_ne_zero (r * Real.cos t, r * Real.sin t)).hasFDerivAt
  constructor
  · refine hd.comp_hasDerivAt (f := fun r => (r * Real.cos t, r * Real.sin t)) r ?_
    have := ((hasDerivAt_id r).mul_const (Real.cos t)).prodMk ((hasDerivAt_id r).mul_const (Real.sin t))
    simpa using this
  · refine hd.comp_hasDerivAt (f := fun t => (r * Real.cos t, r * Real.sin t)) t ?_
    have := ((Real.hasDerivAt_cos t).const_mul r).prodMk ((Real.hasDerivAt_sin t).const_mul r)
    simpa using this

theorem ang : ∫ z : V, (K₁ z * fderiv ℝ φ z (1, 0) + K₂ z * fderiv ℝ φ z (0, 1)) = 0 := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have e : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (K₁ (polarCoord.symm p) * fderiv ℝ φ (polarCoord.symm p) (1, 0)
        + K₂ (polarCoord.symm p) * fderiv ℝ φ (polarCoord.symm p) (0, 1))
      = fderiv ℝ φ (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
          ((2 * Real.pi)⁻¹ • (-Real.sin p.2, Real.cos p.2)) := by
    rintro ⟨r, t⟩ ⟨hr, -⟩
    have hr : 0 < r := hr
    have hs : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
    have hv : ((-Real.sin t, Real.cos t) : V) = (-Real.sin t) • ((1, 0) : V) + Real.cos t • ((0, 1) : V) := by
      simp
    simp only [polarCoord_symm_apply, K₁, K₂, hs, hv, map_smul, map_add, smul_eq_mul]
    have := Real.pi_pos
    field_simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e, Measure.volume_eq_prod,
    setIntegral_prod _ (by
      rw [← Measure.volume_eq_prod]; exact target_int φ hφ hc _ (by fun_prop))]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have hr : 0 < r := hr
  have hp := Real.pi_pos
  have key : ∫ t in (-Real.pi)..Real.pi, fderiv ℝ φ (r * Real.cos t, r * Real.sin t) (-(r * Real.sin t), r * Real.cos t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (polar_deriv φ hφ hc r t).2)]
    · simp
    · exact Continuous.intervalIntegrable
        (((hφ.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply (by fun_prop)) _ _
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at key
  have h2 : ∀ t, fderiv ℝ φ (r * Real.cos t, r * Real.sin t) ((2 * Real.pi)⁻¹ • (-Real.sin t, Real.cos t))
      = ((2 * Real.pi)⁻¹ * r⁻¹) * fderiv ℝ φ (r * Real.cos t, r * Real.sin t) (-(r * Real.sin t), r * Real.cos t) := by
    intro t
    have : ((-(r * Real.sin t), r * Real.cos t) : V) = r • (-Real.sin t, Real.cos t) := by simp
    rw [this, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  simp only [h2]
  rw [integral_const_mul, key, mul_zero]

theorem rad : ∫ z : V, (K₁ z * fderiv ℝ φ z (0, 1) - K₂ z * fderiv ℝ φ z (1, 0)) = φ 0 := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have e : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (K₁ (polarCoord.symm p) * fderiv ℝ φ (polarCoord.symm p) (0, 1)
        - K₂ (polarCoord.symm p) * fderiv ℝ φ (polarCoord.symm p) (1, 0))
      = (-(2 * Real.pi)⁻¹) * fderiv ℝ φ (p.1 * Real.cos p.2, p.1 * Real.sin p.2) (Real.cos p.2, Real.sin p.2) := by
    rintro ⟨r, t⟩ ⟨hr, -⟩
    have hr : 0 < r := hr
    have hs : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
    have hv : ((Real.cos t, Real.sin t) : V) = Real.cos t • ((1, 0) : V) + Real.sin t • ((0, 1) : V) := by
      simp
    simp only [polarCoord_symm_apply, K₁, K₂, hs, hv, map_smul, map_add, smul_eq_mul]
    have := Real.pi_pos
    field_simp
    ring
  have hint := target_int φ hφ hc (fun p => (Real.cos p.2, Real.sin p.2)) (by fun_prop)
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e, integral_const_mul]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  have hsw : ∫ r in Ioi (0:ℝ), ∫ t in Ioo (-Real.pi) Real.pi,
        fderiv ℝ φ (r * Real.cos t, r * Real.sin t) (Real.cos t, Real.sin t)
      = ∫ t in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0:ℝ),
        fderiv ℝ φ (r * Real.cos t, r * Real.sin t) (Real.cos t, Real.sin t) := by
    refine integral_integral_swap (f := fun r t => fderiv ℝ φ (r * Real.cos t, r * Real.sin t) (Real.cos t, Real.sin t)) ?_
    rw [Measure.prod_restrict]; exact hint
  have hin : ∀ t : ℝ, ∫ r in Ioi (0:ℝ), fderiv ℝ φ (r * Real.cos t, r * Real.sin t) (Real.cos t, Real.sin t) = -φ 0 := by
    intro t
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0:V)
    have hz : ∀ r : ℝ, 2 * |R| < r → (r * Real.cos t, r * Real.sin t) ∉ tsupport φ := by
      intro r hr2 h
      have hr : 0 < r := by linarith [abs_nonneg R]
      have h2 := hR h
      rw [mem_ball_zero_iff] at h2
      have h3 := (norm_fst_le _).trans_lt h2
      have h4 := (norm_snd_le _).trans_lt h2
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hr] at h3 h4
      have h5 : 1 ≤ |Real.cos t| + |Real.sin t| := by
        have a := Real.cos_sq_add_sin_sq t
        rw [← sq_abs (Real.cos t), ← sq_abs (Real.sin t)] at a
        nlinarith [abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]
      have h6 := le_abs_self R
      nlinarith
    have hcont : Continuous fun r : ℝ => fderiv ℝ φ (r * Real.cos t, r * Real.sin t) (Real.cos t, Real.sin t) :=
      ((hφ.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply (by fun_prop)
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (m := 0)
      (fun r _ => (polar_deriv φ hφ hc r t).1) ?_ ?_
    · rw [this, zero_sub]; simp [Prod.zero_eq_mk]
    · refine (hcont.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := 2 * |R|))).of_forall_sdiff_eq_zero
        measurableSet_Ioi ?_
      rintro r ⟨hr, hn⟩
      have hr2 : 2 * |R| < r := by
        by_contra h
        exact hn ⟨le_of_lt hr, not_lt.1 h⟩
      have : (r * Real.cos t, r * Real.sin t) ∉ tsupport (fderiv ℝ φ) :=
        fun h => hz r hr2 (tsupport_fderiv_subset ℝ h)
      simp [image_eq_zero_of_notMem_tsupport this]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (2 * |R|)] with r hr
      exact (image_eq_zero_of_notMem_tsupport (hz r hr)).symm
  rw [hsw]
  simp only [hin]
  have hp := Real.pi_pos
  simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le (by linarith : -Real.pi ≤ Real.pi), smul_eq_mul]
  field_simp
  ring

end kernel

/-- a combination of both components tested against two functions -/
theorem test (Q : ℝ) (h1 : 1 < Q) (h2 : Q < 2) (ω : V → ℝ) (hω : MemLp ω (ENNReal.ofReal Q) volume)
    (a b : V → ℝ) (ha : Continuous a) (ha' : HasCompactSupport a) (hb : Continuous b) (hb' : HasCompactSupport b) :
    ∫ x, (w₁ ω x * a x + w₂ ω x * b x) = ∫ y, ω y * ∫ x, (K₁ (x - y) * a x + K₂ (x - y) * b x) := by
  obtain ⟨A, hA⟩ := ha'.exists_bound_of_continuous ha
  obtain ⟨B, hB⟩ := hb'.exists_bound_of_continuous hb
  have j1 := joint K₁ mK1 bd1 Q h1 h2 ω hω a (ha.integrable_of_hasCompactSupport ha') A hA
  have j2 := joint K₂ mK2 bd2 Q h1 h2 ω hω b (hb.integrable_of_hasCompactSupport hb') B hB
  have sw := integral_integral_swap (f := fun x y => K₁ (x - y) * ω y * a x + K₂ (x - y) * ω y * b x) (j1.add j2)
  calc _ = ∫ x, ∫ y, (K₁ (x - y) * ω y * a x + K₂ (x - y) * ω y * b x) := by
        refine integral_congr_ae ?_
        filter_upwards [sect K₁ mK1 bd1 Q h1 h2 ω hω, sect K₂ mK2 bd2 Q h1 h2 ω hω] with x s1 s2
        rw [integral_add (s1.mul_const _) (s2.mul_const _), integral_mul_const, integral_mul_const]
        rfl
    _ = _ := sw
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        beta_reduce
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce; ring

theorem shift (φ : V → ℝ) (y x : V) : fderiv ℝ (fun z => φ (z + y)) x = fderiv ℝ φ (x + y) :=
  fderiv_comp_add_right y

end P378937

open OMA.S_mo_378937_c2 P378937 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_378937_c2.main := by
  intro Q h1 h2 ω hω
  refine ⟨?_, locint K₁ mK1 bd1 Q h1 h2 ω hω, locint K₂ mK2 bd2 Q h1 h2 ω hω, ?_⟩
  · filter_upwards [sect K₁ mK1 bd1 Q h1 h2 ω hω, sect K₂ mK2 bd2 Q h1 h2 ω hω] with x s1 s2 using ⟨s1, s2⟩
  · intro φ hφ hc
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hd : ∀ v : ℝ × ℝ, Continuous fun x => fderiv ℝ φ x v := fun v =>
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hd' : ∀ v : ℝ × ℝ, HasCompactSupport fun x => fderiv ℝ φ x v := fun v => hc.fderiv_apply ℝ v
    have hs1 : ∀ y : ℝ × ℝ, ContDiff ℝ 1 fun z => φ (z + y) := fun y => hφ1.comp (by fun_prop)
    have hs2 : ∀ y : ℝ × ℝ, HasCompactSupport fun z => φ (z + y) := fun y =>
      hc.comp_homeomorph (Homeomorph.addRight y)
    constructor
    · rw [test Q h1 h2 ω hω _ _ (hd _) (hd' _) (hd _) (hd' _)]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      have := ang _ (hs1 y) (hs2 y)
      simp only [shift] at this
      beta_reduce
      rw [← integral_add_right_eq_self _ y]
      simp only [add_sub_cancel_right, this, mul_zero, Pi.zero_apply]
    · have e : ∀ x, w₁ ω x * fderiv ℝ φ x (0, 1) - w₂ ω x * fderiv ℝ φ x (1, 0)
          = w₁ ω x * fderiv ℝ φ x (0, 1) + w₂ ω x * (fun x => -fderiv ℝ φ x (1, 0)) x := fun x => by ring
      simp only [e]
      refine (test Q h1 h2 ω hω (fun x => fderiv ℝ φ x (0, 1)) (fun x => -fderiv ℝ φ x (1, 0)) (hd _) (hd' _) (hd _).neg
        ((hd' (1, 0)).comp_left (g := fun t => -t) neg_zero)).trans ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have := rad _ (hs1 y) (hs2 y)
      simp only [shift, zero_add] at this
      beta_reduce
      rw [← integral_add_right_eq_self _ y]
      simp only [add_sub_cancel_right, mul_neg, ← sub_eq_add_neg, this]
