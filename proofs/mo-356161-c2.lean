import OMAStatements.S_mo_356161_c2
import Mathlib

namespace W4a356161

open MeasureTheory OMA.S_mo_356161_c2 Set

/-- The value at the left end is controlled by the function and its derivative on `[a, a+1]`. -/
theorem sobolev {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (a : ℝ) :
    ‖f a‖ ^ 2 ≤ 2 * ∫ x in a..(a + 1), (‖f x‖ ^ 2 + ‖f' x‖ ^ 2) := by
  have hab : a ≤ a + 1 := by linarith
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have c1 : Continuous fun x => ‖f x‖ ^ 2 := cf.norm.pow 2
  have c2 : Continuous fun x => ‖f' x‖ ^ 2 := hc.norm.pow 2
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc (a := a) (b := a + 1)).exists_isMinOn ⟨a, le_rfl, hab⟩ c1.continuousOn
  have h1 : ‖f x‖ ^ 2 ≤ ∫ y in a..(a + 1), ‖f y‖ ^ 2 := by
    have := intervalIntegral.integral_mono_on (μ := volume) hab (f := fun _ => ‖f x‖ ^ 2) (g := fun y => ‖f y‖ ^ 2)
      (continuous_const.intervalIntegrable _ _) (c1.intervalIntegrable _ _) fun y hy => isMinOn_iff.mp hmin y hy
    simpa using this
  set J : ℝ := ∫ y in a..(a + 1), ‖f' y‖ with hJ
  have h2 : ‖f x - f a‖ ≤ J := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y) (hc.intervalIntegrable a x)]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun y => norm_nonneg _) (hc.norm.intervalIntegrable _ _)
  have h3 : J ^ 2 ≤ ∫ y in a..(a + 1), ‖f' y‖ ^ 2 := by
    have h0 : 0 ≤ ∫ y in a..(a + 1), (‖f' y‖ ^ 2 - (2 * J * ‖f' y‖ - J ^ 2)) :=
      intervalIntegral.integral_nonneg hab fun y _ => by nlinarith [sq_nonneg (‖f' y‖ - J)]
    have i2 : IntervalIntegrable (fun y => 2 * J * ‖f' y‖) volume a (a + 1) :=
      (continuous_const.mul hc.norm).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (c2.intervalIntegrable _ _)
      (i2.sub (continuous_const.intervalIntegrable _ _)),
      intervalIntegral.integral_sub i2 (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, ← hJ, intervalIntegral.integral_const] at h0
    simp only [add_sub_cancel_left, one_smul] at h0
    nlinarith
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hab fun y _ => norm_nonneg _
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  have h4 : ‖f a‖ ≤ ‖f x‖ + J := by
    calc ‖f a‖ = ‖f x - (f x - f a)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f x‖ + ‖f x - f a‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  have h5 : ‖f a‖ ^ 2 ≤ (‖f x‖ + J) ^ 2 := by gcongr
  nlinarith [sq_nonneg (‖f x‖ - J)]

/-- The transform of a function supported in `[-π, π]` is differentiable. -/
theorem hasDeriv_ft {g : ℝ → ℂ} (hg : Integrable g) (hs : ∀ θ, Real.pi < |θ| → g θ = 0) (x : ℝ) :
    HasDerivAt (ft g) (ft (fun θ => -((θ : ℂ) * Complex.I) * g θ) x) x := by
  have hm : ∀ y : ℝ, Continuous fun θ : ℝ => Complex.exp (-(y : ℂ) * (θ : ℂ) * Complex.I) := fun y => by fun_prop
  have hn : ∀ y θ : ℝ, ‖Complex.exp (-(y : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := fun y θ => by
    have : -(y : ℂ) * (θ : ℂ) * Complex.I = ((-y * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (y : ℝ) (θ : ℝ) => g θ * Complex.exp (-(y : ℂ) * (θ : ℂ) * Complex.I))
    (F' := fun (y : ℝ) (θ : ℝ) => -((θ : ℂ) * Complex.I) * g θ * Complex.exp (-(y : ℂ) * (θ : ℂ) * Complex.I))
    (x₀ := x) (s := Set.univ) (bound := fun θ => Real.pi * ‖g θ‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => hg.aestronglyMeasurable.mul (hm y).aestronglyMeasurable) ?_ ?_ ?_
    (hg.norm.const_mul _) ?_).2
  · refine hg.mono (hg.aestronglyMeasurable.mul (hm x).aestronglyMeasurable) (Filter.Eventually.of_forall fun θ => ?_)
    rw [norm_mul, hn, mul_one]
  · exact ((by fun_prop : Continuous fun θ : ℝ => -((θ : ℂ) * Complex.I)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable).mul (hm x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ y _ => ?_
    rw [norm_mul, hn, mul_one, norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    by_cases h : Real.pi < |θ|
    · simp [hs θ h]
    · exact mul_le_mul_of_nonneg_right (not_lt.mp h) (norm_nonneg _)
  · refine Filter.Eventually.of_forall fun θ y _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ) * (θ : ℂ) * Complex.I) (-1 * (θ : ℂ) * Complex.I) y := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      exact (h0.fun_neg.mul_const _).mul_const _
    have h2 := (h1.cexp).const_mul (g θ)
    refine h2.congr_deriv ?_
    ring

end W4a356161

open W4a356161 MeasureTheory OMA.S_mo_356161_c2 Set in
theorem OMA.solution : type_of% @OMA.S_mo_356161_c2.main := by
  intro α C hα hC hB F hF
  have hpi := Real.pi_pos
  let I : Set ℝ := Ioc (-Real.pi) Real.pi
  have hIm : MeasurableSet I := measurableSet_Ioc
  let g : ℝ → ℂ := I.indicator F
  let m : ℝ → ℂ := fun θ => -((θ : ℂ) * Complex.I)
  let g' : ℝ → ℂ := fun θ => m θ * g θ
  have cm : Continuous m := by fun_prop
  have nm : ∀ θ, ‖m θ‖ = |θ| := fun θ => by simp [m]
  have hg2 : MemLp g 2 := (memLp_indicator_iff_restrict hIm).mpr hF
  have hg1 : Integrable g := by
    rw [integrable_indicator_iff hIm]
    exact hF.integrable (by norm_num)
  have hs : ∀ θ, Real.pi < |θ| → g θ = 0 := by
    intro θ h
    refine indicator_of_notMem (fun hθ => ?_) _
    exact absurd (abs_le.mpr ⟨hθ.1.le, hθ.2⟩) (not_le.mpr h)
  have hb : ∀ θ, ‖g' θ‖ ≤ Real.pi * ‖g θ‖ := by
    intro θ
    rw [norm_mul, nm]
    by_cases h : Real.pi < |θ|
    · simp [hs θ h]
    · exact mul_le_mul_of_nonneg_right (not_lt.mp h) (norm_nonneg _)
  have hgm' : AEStronglyMeasurable g' volume := cm.aestronglyMeasurable.mul hg1.aestronglyMeasurable
  have hg2' : MemLp g' 2 := hg2.of_le_mul hgm' (Filter.Eventually.of_forall hb)
  have hg1' : Integrable g' := (hg1.norm.const_mul Real.pi).mono' hgm' (Filter.Eventually.of_forall hb)
  have hs' : ∀ θ, Real.pi < |θ| → g' θ = 0 := fun θ h => by
    change m θ * g θ = 0
    rw [hs θ h, mul_zero]
  have d1 : ∀ x, HasDerivAt (ft g) (ft g' x) x := hasDeriv_ft hg1 hs
  have c2 : Continuous (ft g') := continuous_iff_continuousAt.mpr fun x => (hasDeriv_ft hg1' hs' x).continuousAt
  have c1 : Continuous (ft g) := continuous_iff_continuousAt.mpr fun x => (d1 x).continuousAt
  -- the coefficients are values of the transform
  have hcoeff : ∀ n : ℕ, ‖coeff F n‖ ^ 2 * 2 ≤ ‖ft g n‖ ^ 2 := by
    intro n
    have e : ft g n = ∫ θ in (-Real.pi)..Real.pi, F θ * Complex.exp (-((n : ℝ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator hIm]
      unfold ft
      congr 1
      funext θ
      by_cases h : θ ∈ I
      · simp [g, h]
      · simp [g, h]
    unfold coeff
    rw [← e, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  let W : ℝ → ℝ := fun x => (1 / |x|) ^ (2 * α)
  let h : ℝ → ENNReal := fun x => ENNReal.ofReal (W x * ‖ft g x‖ ^ 2) + ENNReal.ofReal (W x * ‖ft g' x‖ ^ 2)
  have h4 : (0 : ℝ) < 4 ^ α := by positivity
  -- one term
  have term : ∀ n : ℕ, ENNReal.ofReal (‖coeff F (n + 1)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * α))) ≤
      ENNReal.ofReal (4 ^ α) * ∫⁻ x in Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1), h x := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let w : ℝ := ((n : ℝ) + 1) ^ (-(2 * α))
    have hw : 0 ≤ w := by positivity
    have hs1 := sobolev d1 c2 ((n : ℝ) + 1)
    have hc := hcoeff (n + 1)
    push_cast at hc
    have c3 : Continuous fun x => w * (‖ft g x‖ ^ 2 + ‖ft g' x‖ ^ 2) :=
      continuous_const.mul ((c1.norm.pow 2).add (c2.norm.pow 2))
    have e1 : ‖coeff F (n + 1)‖ ^ 2 * w ≤ ∫ x in Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1),
        w * (‖ft g x‖ ^ 2 + ‖ft g' x‖ ^ 2) := by
      rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) hw
    refine (ENNReal.ofReal_le_ofReal e1).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (c3.integrableOn_Ioc)
      (Filter.Eventually.of_forall fun x => by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
    have hx0 : 0 < x := hn.trans hx.1
    have hwx : w ≤ 4 ^ α * W x := by
      have e4 : (4 : ℝ) ^ α = 2 ^ (2 * α) := by
        rw [Real.rpow_mul (by norm_num)]; norm_num
      change ((n : ℝ) + 1) ^ (-(2 * α)) ≤ 4 ^ α * (1 / |x|) ^ (2 * α)
      rw [e4, ← Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg hn.le, ← Real.inv_rpow hn.le,
        abs_of_pos hx0]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hn hx0]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith [hx.2]
    have hWx : 0 ≤ W x := by positivity
    change _ ≤ ENNReal.ofReal (4 ^ α) * (ENNReal.ofReal _ + ENNReal.ofReal _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul h4.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : 0 ≤ ‖ft g x‖ ^ 2 + ‖ft g' x‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hwx hq]
  -- sum over the disjoint intervals
  have hsum : ∑' n : ℕ, ∫⁻ x in Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1), h x ≤ ∫⁻ x, h x := by
    rw [← lintegral_iUnion (fun n => measurableSet_Ioc)]
    · exact setLIntegral_le_lintegral _ _
    · intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        linarith [hx.2, hy.1]
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
        linarith [hx.1, hy.2]
  let R : ENNReal := ∫⁻ θ, ENNReal.ofReal (|θ| ^ (2 * α) * ‖g θ‖ ^ 2)
  have hB2 : ∫⁻ x, ENNReal.ofReal (W x * ‖ft g' x‖ ^ 2) ≤ ENNReal.ofReal C * (ENNReal.ofReal (Real.pi ^ 2) * R) := by
    refine (hB g' hg1' hg2').trans ?_
    gcongr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun θ => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : ‖g' θ‖ ^ 2 ≤ (Real.pi * ‖g θ‖) ^ 2 := by gcongr; exact hb θ
    have h7 : 0 ≤ |θ| ^ (2 * α) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h6 h7]
  have hWm : Measurable W := by
    change Measurable fun x : ℝ => (1 / |x|) ^ (2 * α)
    fun_prop
  have hh : ∫⁻ x, h x ≤ ENNReal.ofReal C * R + ENNReal.ofReal C * (ENNReal.ofReal (Real.pi ^ 2) * R) := by
    change ∫⁻ x, (_ + _) ≤ _
    have hmeas : Measurable fun x => ENNReal.ofReal (W x * ‖ft g x‖ ^ 2) :=
      (hWm.mul (c1.norm.pow 2).measurable).ennreal_ofReal
    rw [lintegral_add_left hmeas]
    exact add_le_add (hB g hg1 hg2) hB2
  have hR : R = ∫⁻ θ in Ioc (-Real.pi) Real.pi, ENNReal.ofReal (‖F θ‖ ^ 2 * |θ| ^ (2 * α)) := by
    rw [← lintegral_indicator hIm]
    refine lintegral_congr fun θ => ?_
    by_cases hθ : θ ∈ I
    · rw [indicator_of_mem hθ, mul_comm]
      simp [g, hθ]
    · rw [indicator_of_notMem hθ]
      simp [g, hθ]
  calc ∑' n : ℕ, ENNReal.ofReal (‖coeff F (n + 1)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * α)))
      ≤ ∑' n : ℕ, ENNReal.ofReal (4 ^ α) * ∫⁻ x in Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1), h x := ENNReal.tsum_le_tsum term
    _ = ENNReal.ofReal (4 ^ α) * ∑' n : ℕ, ∫⁻ x in Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1), h x := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (4 ^ α) *
        (ENNReal.ofReal C * R + ENNReal.ofReal C * (ENNReal.ofReal (Real.pi ^ 2) * R)) := by
        gcongr
        exact hsum.trans hh
    _ = _ := by
        rw [← hR, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h4.le,
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
        ring
