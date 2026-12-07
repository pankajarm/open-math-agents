import OMAStatements.S_mo_133632
import Mathlib

namespace OMA.W272

open MeasureTheory Complex Set Filter Topology

noncomputable def ff (x : ℝ) : ℂ := ((|x| * Real.exp (-|x|) : ℝ) : ℂ)

noncomputable def FF (z : ℂ) : ℂ := 1 / (1 + I * z) ^ 2 + 1 / (1 - I * z) ^ 2

theorem ff_cont : Continuous ff := by unfold ff; fun_prop

theorem ff_norm (x : ℝ) : ‖ff x‖ = |x| * Real.exp (-|x|) := by
  unfold ff
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem ff_bound (x : ℝ) : ‖ff x‖ ≤ 7 * (1 + x ^ 2)⁻¹ := by
  rw [ff_norm]
  set t := |x| with ht
  have t0 : 0 ≤ t := abs_nonneg x
  have hx2 : x ^ 2 = t ^ 2 := (sq_abs x).symm
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h3 := Real.pow_div_factorial_le_exp (x := t) t0 3
  have h6 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h3
  have he := Real.exp_pos t
  rw [Real.exp_neg, hx2, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ he (by positivity)]
  have : t ^ 3 ≤ 6 * Real.exp t := by
    have := (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mp h3; linarith
  nlinarith

theorem ff_int : Integrable ff :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul 7) ff_cont.aestronglyMeasurable
    (Eventually.of_forall ff_bound)

theorem L (c : ℂ) (hc : c.re = 1) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) * exp (-(c * x)) = 1 / c ^ 2 := by
  have c0 : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  set G : ℝ → ℂ := fun x => -((x : ℂ) / c + 1 / c ^ 2) * exp (-(c * x)) with hG
  have hnorm : ∀ x : ℝ, ‖exp (-(c * x))‖ = Real.exp (-x) := by
    intro x; rw [Complex.norm_exp]; simp [Complex.mul_re, hc]
  have hderiv : ∀ x : ℝ, HasDerivAt G ((x : ℂ) * exp (-(c * x))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => -(c * (x : ℂ))) (-(c * 1)) x := (h1.const_mul c).neg
    have h3 := h2.cexp
    have h4 : HasDerivAt (fun x : ℝ => -((x : ℂ) / c + 1 / c ^ 2)) (-(1 / c)) x :=
      ((h1.div_const c).add_const _).neg
    refine (h4.mul h3).congr_deriv ?_
    field_simp
    ring
  have hint : IntegrableOn (fun x : ℝ => (x : ℂ) * exp (-(c * x))) (Ioi 0) := by
    have hg := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    refine Integrable.mono' hg (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    norm_num
    rw [mul_comm]
  have hlim0 : Tendsto (fun x : ℝ => exp (-(c * x))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm]
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim1 : Tendsto (fun x : ℝ => (x : ℂ) * exp (-(c * x))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, pow_one]
  have hlim : Tendsto G atTop (𝓝 0) := by
    have := (hlim1.const_mul (-(1 / c))).add (hlim0.const_mul (-(1 / c ^ 2)))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun x => ?_)
    simp only [hG]
    field_simp
    ring
  have := integral_Ioi_of_hasDerivAt_of_tendsto (f := G) (a := 0)
    ((hderiv 0).continuousAt.continuousWithinAt) (fun x _ => hderiv x) hint hlim
  rw [this]
  simp [hG]

theorem ft (ξ : ℝ) :
    FF ξ = ∫ x : ℝ, exp (-I * (ξ : ℂ) * (x : ℂ)) * ff x := by
  set h : ℝ → ℂ := fun x => exp (-I * (ξ : ℂ) * (x : ℂ)) * ff x with hh
  have hint : Integrable h := by
    refine Integrable.mono' ff_int.norm (Continuous.aestronglyMeasurable (by have := ff_cont; fun_prop)) (Eventually.of_forall fun x => ?_)
    simp only [hh, norm_mul, Complex.norm_exp]
    simp
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn]
  have e1 := integral_comp_neg_Ioi 0 h
  rw [neg_zero] at e1
  rw [← e1]
  have e2 : ∫ x in Ioi (0 : ℝ), h (-x) = ∫ x in Ioi (0 : ℝ), (x : ℂ) * exp (-((1 - I * ξ) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [hh, ff]
    rw [abs_neg, abs_of_pos (mem_Ioi.mp hx)]
    push_cast
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  have e3 : ∫ x in Ioi (0 : ℝ), h x = ∫ x in Ioi (0 : ℝ), (x : ℂ) * exp (-((1 + I * ξ) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [hh, ff]
    rw [abs_of_pos (mem_Ioi.mp hx)]
    push_cast
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  rw [e2, e3, L _ (by simp), L _ (by simp), FF, add_comm]

theorem ne1 (z : ℂ) (hz : |z.im| < 1) : 1 + I * z ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  have := abs_lt.mp hz
  linarith

theorem ne2 (z : ℂ) (hz : |z.im| < 1) : 1 - I * z ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  have := abs_lt.mp hz
  linarith

theorem FF_diff (z : ℂ) (hz : |z.im| < 1) : DifferentiableAt ℂ FF z := by
  have d1 : DifferentiableAt ℂ (fun z : ℂ => (1 + I * z) ^ 2) z := by fun_prop
  have d2 : DifferentiableAt ℂ (fun z : ℂ => (1 - I * z) ^ 2) z := by fun_prop
  exact ((differentiableAt_const _).div d1 (pow_ne_zero 2 (ne1 z hz))).add
    ((differentiableAt_const _).div d2 (pow_ne_zero 2 (ne2 z hz)))

theorem B (w : ℂ) (d : ℝ) (d0 : 0 < d) (d1 : d ≤ 1) (hw : d ≤ w.re) :
    ‖1 / w ^ 2‖ ≤ 1 / d ^ 2 * (1 + w.im ^ 2)⁻¹ := by
  rw [norm_div, norm_one, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  have key : d ^ 2 * (1 + w.im ^ 2) ≤ w.re * w.re + w.im * w.im := by
    have : d ^ 2 ≤ w.re * w.re := by nlinarith
    have : d ^ 2 * w.im ^ 2 ≤ w.im * w.im := by
      have : d ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg w.im]
    nlinarith
  calc 1 / (w.re * w.re + w.im * w.im) ≤ 1 / (d ^ 2 * (1 + w.im ^ 2)) :=
        one_div_le_one_div_of_le (by positivity) key
    _ = 1 / d ^ 2 * (1 + w.im ^ 2)⁻¹ := by rw [one_div, one_div, mul_inv]

theorem slice_bound (b η ξ : ℝ) (b1 : b < 1) (hη : |η| ≤ b) :
    ‖FF ((ξ : ℂ) + η * I)‖ ≤ 2 / (1 - b) ^ 2 * (1 + ξ ^ 2)⁻¹ := by
  have hb := abs_le.mp hη
  have b0 : 0 ≤ b := le_trans (abs_nonneg η) hη
  unfold FF
  refine (norm_add_le _ _).trans ?_
  have k1 := B (1 + I * ((ξ : ℂ) + η * I)) (1 - b) (by linarith) (by linarith)
    (by simp; linarith)
  have k2 := B (1 - I * ((ξ : ℂ) + η * I)) (1 - b) (by linarith) (by linarith)
    (by simp; linarith)
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re] at k1 k2
  have e : 2 / (1 - b) ^ 2 * (1 + ξ ^ 2)⁻¹ =
      1 / (1 - b) ^ 2 * (1 + ξ ^ 2)⁻¹ + 1 / (1 - b) ^ 2 * (1 + ξ ^ 2)⁻¹ := by ring
  rw [e]
  have h1 : (0 + (0 * (ξ + (0 * η - 1 * 0)) + 1 * (0 + (0 * 0 + 1 * η)))) = η := by ring
  refine add_le_add (le_of_le_of_eq k1 ?_) (le_of_le_of_eq k2 ?_) <;> ring_nf

theorem slice_cont (η : ℝ) (hη : |η| < 1) : Continuous fun ξ : ℝ => FF ((ξ : ℂ) + η * I) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  have : |((ξ : ℂ) + η * I).im| < 1 := by simpa using hη
  exact (FF_diff _ this).continuousAt.comp (f := fun ξ : ℝ => (ξ : ℂ) + η * I) (by fun_prop)

theorem slice_int (η b : ℝ) (b1 : b < 1) (hη : |η| ≤ b) :
    Integrable fun ξ : ℝ => FF ((ξ : ℂ) + η * I) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 / (1 - b) ^ 2))
    (slice_cont η (lt_of_le_of_lt hη b1)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => slice_bound b η ξ b1 hη)

end OMA.W272

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_133632.main := by
  refine ⟨1, OMA.W272.ff, OMA.W272.FF, one_pos, OMA.W272.ff_cont, OMA.W272.ff_int,
    OMA.W272.ft, fun z hz => (OMA.W272.FF_diff z hz).differentiableWithinAt,
    fun η hη => OMA.W272.slice_int η |η| hη le_rfl, fun b _ hb1 => ?_, ?_⟩
  · refine ⟨∫ ξ : ℝ, 2 / (1 - b) ^ 2 * (1 + ξ ^ 2)⁻¹, fun η hη => ?_⟩
    exact integral_mono (OMA.W272.slice_int η b hb1 hη.le).norm
      (integrable_inv_one_add_sq.const_mul _)
      (fun ξ => OMA.W272.slice_bound b η ξ hb1 hη.le)
  · rintro ⟨C, hC⟩
    have h := hC (|C| + 1)
    rw [OMA.W272.ff_norm] at h
    have ha : |(|C| + 1)| = |C| + 1 := abs_of_pos (by positivity)
    rw [ha, neg_one_mul] at h
    have he := Real.exp_pos (-(|C| + 1))
    have := le_of_mul_le_mul_right h he
    have := le_abs_self C
    linarith
