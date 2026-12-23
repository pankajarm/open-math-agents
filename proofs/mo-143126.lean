import OMAStatements.S_mo_143126
import Mathlib

namespace OMA.Pf_mo_143126

open MeasureTheory Filter Topology Set
open OMA.S_mo_143126

lemma base_ge_one (σ x : ℝ) : 1 ≤ denomBase σ x := by
  unfold denomBase; nlinarith [sq_nonneg (x * σ)]

lemma base_pos (σ x : ℝ) : 0 < denomBase σ x := lt_of_lt_of_le one_pos (base_ge_one σ x)

lemma base_differentiable (σ : ℝ) : Differentiable ℝ (denomBase σ) := by
  unfold denomBase; fun_prop

lemma smooth_differentiable (α β σ L : ℝ) : Differentiable ℝ (smoothFactor α β σ L) := by
  have hb := base_differentiable σ
  have hbC : Differentiable ℝ (fun x : ℝ => (denomBase σ x : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hb
  have hpow : Differentiable ℝ (fun x : ℝ => denomBase σ x ^ L) := by
    intro x
    exact (hb x).rpow_const (Or.inl (base_pos σ x).ne')
  have hpowC : Differentiable ℝ (fun x : ℝ => ((denomBase σ x ^ L : ℝ) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hpow
  have hid : Differentiable ℝ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.differentiable
  have hnum : Differentiable ℝ (fun x : ℝ => (α : ℂ) - Complex.I * (x : ℂ) * (β : ℂ)) := by
    fun_prop
  have hq : Differentiable ℝ
      (fun x : ℝ => ((α : ℂ) - Complex.I * (x : ℂ) * (β : ℂ)) / (denomBase σ x : ℂ)) := by
    intro x
    exact (hnum x).div (hbC x) (by exact_mod_cast (base_pos σ x).ne')
  have he : Differentiable ℝ (fun x : ℝ =>
      Complex.exp (((α : ℂ) - Complex.I * (x : ℂ) * (β : ℂ)) / (denomBase σ x : ℂ))) := by
    intro x
    exact (hq x).cexp
  intro x
  have hne : ((denomBase σ x ^ L : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (base_pos σ x) L).ne'
  exact (he x).div (hpowC x) hne

lemma smooth_zero (α β σ L : ℝ) : smoothFactor α β σ L 0 = (Real.exp α : ℂ) := by
  simp [smoothFactor, denomBase]

lemma smooth_norm (α β σ L x : ℝ) :
    ‖smoothFactor α β σ L x‖ = Real.exp (α / denomBase σ x) / denomBase σ x ^ L := by
  unfold smoothFactor
  rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (base_pos σ x) L)]
  congr 2
  rw [Complex.div_ofReal_re]
  simp

/-- The difference quotient of the smooth factor at `0`, continuously extended. -/
noncomputable def quot (α β σ L : ℝ) : ℝ → ℂ := dslope (smoothFactor α β σ L) 0

lemma quot_continuous (α β σ L : ℝ) : Continuous (quot α β σ L) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    exact continuousAt_dslope_same.2 (smooth_differentiable α β σ L 0)
  · exact (continuousAt_dslope_of_ne hx).2 (smooth_differentiable α β σ L).continuous.continuousAt

lemma integrand_split (α β σ L : ℝ) {x : ℝ} (hx : x ≠ 0) :
    integrandOne α β σ L x = quot α β σ L x + (Real.exp α : ℂ) * ((x⁻¹ : ℝ) : ℂ) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  unfold integrandOne quot
  rw [dslope_of_ne _ hx, slope_def_module, smooth_zero]
  simp only [sub_zero, Complex.real_smul, Complex.ofReal_inv]
  field_simp
  ring

lemma integrand_measurable (α β σ L : ℝ) : Measurable (integrandOne α β σ L) := by
  unfold integrandOne
  exact (smooth_differentiable α β σ L).continuous.measurable.div
    Complex.continuous_ofReal.measurable

/-- Part 1. -/
lemma not_integrable_near_zero (α β σ L δ : ℝ) (hδ : 0 < δ) :
    ¬ IntegrableOn (integrandOne α β σ L) (Ioo 0 δ) := by
  intro hint
  have hcont := (smooth_differentiable α β σ L).continuous
  have h0 : 0 < ‖smoothFactor α β σ L 0‖ := by
    rw [smooth_zero]; simp [Real.exp_pos]
  set m := ‖smoothFactor α β σ L 0‖ / 2 with hm
  have hmpos : 0 < m := by positivity
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), m < ‖smoothFactor α β σ L x‖ :=
    (hcont.norm.continuousAt (x := 0)).eventually (lt_mem_nhds (by rw [hm]; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set d := min δ r with hd
  have hdpos : 0 < d := lt_min hδ hr
  have hint2 : IntegrableOn (integrandOne α β σ L) (Ioo 0 d) :=
    hint.mono_set (Ioo_subset_Ioo le_rfl (min_le_left _ _))
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 d) := by
    have hbig : IntegrableOn (fun x : ℝ => m⁻¹ * ‖integrandOne α β σ L x‖) (Ioo 0 d) :=
      hint2.norm.const_mul _
    refine Integrable.mono' hbig (measurable_inv.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall (fun x hx => ?_)
    have hxpos : 0 < x := hx.1
    have hxr : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]
      exact lt_of_lt_of_le hx.2 (min_le_right _ _)
    have hlow := hball hxr
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hxpos)]
    unfold integrandOne
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
    rw [inv_mul_eq_div, le_div_iff₀ hmpos, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hlow.le (inv_pos.2 hxpos).le
  have hii : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 d := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hdpos.le]
    exact hinv
  rw [intervalIntegrable_inv_iff] at hii
  rcases hii with h | h
  · exact hdpos.ne h
  · exact h left_mem_uIcc

/-- Part 2 (a). -/
lemma integrable_tail (α β σ L ε : ℝ) (hσ : 0 < σ) (hL : 0 < L) (hε : 0 < ε) :
    IntegrableOn (integrandOne α β σ L) (Ioi ε) := by
  have hpw : IntegrableOn (fun x : ℝ => x ^ (-(2 * L) - 1)) (Ioi ε) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hε
  have hbig : IntegrableOn
      (fun x : ℝ => Real.exp |α| * (σ ^ (2 * L))⁻¹ * x ^ (-(2 * L) - 1)) (Ioi ε) :=
    hpw.const_mul _
  refine Integrable.mono' hbig (integrand_measurable α β σ L).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall (fun x hx => ?_)
  have hxpos : 0 < x := lt_trans hε hx
  have hB := base_ge_one σ x
  have hBpos := base_pos σ x
  unfold integrandOne
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos, smooth_norm]
  have h1 : Real.exp (α / denomBase σ x) ≤ Real.exp |α| := by
    apply Real.exp_le_exp.2
    calc α / denomBase σ x ≤ |α / denomBase σ x| := le_abs_self _
      _ = |α| / denomBase σ x := by rw [abs_div, abs_of_pos hBpos]
      _ ≤ |α| := div_le_self (abs_nonneg α) hB
  have hsx : 0 < σ * x := mul_pos hσ hxpos
  have h2 : σ ^ (2 * L) * x ^ (2 * L) ≤ denomBase σ x ^ L := by
    rw [← Real.mul_rpow hσ.le hxpos.le, Real.rpow_mul hsx.le, Real.rpow_two]
    apply Real.rpow_le_rpow (sq_nonneg _) _ hL.le
    unfold denomBase; nlinarith
  have hs : 0 < σ ^ (2 * L) := Real.rpow_pos_of_pos hσ _
  have hx2 : 0 < x ^ (2 * L) := Real.rpow_pos_of_pos hxpos _
  have hDL : 0 < denomBase σ x ^ L := Real.rpow_pos_of_pos hBpos _
  have hxe : x ^ (-(2 * L) - 1) = (x ^ (2 * L))⁻¹ * x⁻¹ := by
    rw [Real.rpow_sub hxpos, Real.rpow_neg hxpos.le, Real.rpow_one, div_eq_mul_inv]
  rw [hxe]
  have h3 : Real.exp (α / denomBase σ x) / denomBase σ x ^ L ≤
      Real.exp |α| * (σ ^ (2 * L))⁻¹ * (x ^ (2 * L))⁻¹ := by
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv]
    exact div_le_div₀ (Real.exp_pos _).le h1 (mul_pos hs hx2) h2
  calc Real.exp (α / denomBase σ x) / denomBase σ x ^ L / x
      = Real.exp (α / denomBase σ x) / denomBase σ x ^ L * x⁻¹ := div_eq_mul_inv _ _
    _ ≤ Real.exp |α| * (σ ^ (2 * L))⁻¹ * (x ^ (2 * L))⁻¹ * x⁻¹ :=
        mul_le_mul_of_nonneg_right h3 (inv_pos.2 hxpos).le
    _ = Real.exp |α| * (σ ^ (2 * L))⁻¹ * ((x ^ (2 * L))⁻¹ * x⁻¹) := by ring

/-- The truncated integral for `0 < ε < 1`. -/
lemma truncated_eq (α β σ L ε : ℝ) (hσ : 0 < σ) (hL : 0 < L) (hε : 0 < ε) (hε1 : ε < 1) :
    (∫ x in Ioi ε, integrandOne α β σ L x) + ((Real.exp α * Real.log ε : ℝ) : ℂ) =
      (∫ x in ε..1, quot α β σ L x) + ∫ x in Ioi 1, integrandOne α β σ L x := by
  have hq := quot_continuous α β σ L
  rw [← intervalIntegral.integral_interval_add_Ioi (integrable_tail α β σ L ε hσ hL hε)
    (integrable_tail α β σ L 1 hσ hL one_pos)]
  have hcongr : ∫ x in ε..1, integrandOne α β σ L x =
      ∫ x in ε..1, (quot α β σ L x + (Real.exp α : ℂ) * ((x⁻¹ : ℝ) : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hε1.le] at hx
    exact integrand_split α β σ L (lt_of_lt_of_le hε hx.1).ne'
  have hinvI : IntervalIntegrable (fun x : ℝ => x⁻¹) volume ε 1 := by
    rw [intervalIntegrable_inv_iff]
    right
    rw [uIcc_of_le hε1.le]
    intro h
    exact absurd h.1 (not_le.2 hε)
  have hinvC : IntervalIntegrable (fun x : ℝ => (Real.exp α : ℂ) * ((x⁻¹ : ℝ) : ℂ)) volume ε 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hε1.le]
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    exact continuousOn_inv₀.mono (fun x hx => (lt_of_lt_of_le hε hx.1).ne')
  rw [hcongr, intervalIntegral.integral_add (hq.intervalIntegrable _ _) hinvC,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_inv_of_pos hε one_pos, one_div, Real.log_inv]
  push_cast
  ring

/-- Part 2 (b). -/
lemma truncated_tendsto (α β σ L : ℝ) (hσ : 0 < σ) (hL : 0 < L) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, integrandOne α β σ L x) +
        ((Real.exp α * Real.log ε : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((∫ x in (0:ℝ)..1, quot α β σ L x) + ∫ x in Ioi 1, integrandOne α β σ L x)) := by
  have hq := quot_continuous α β σ L
  have hprim : Continuous (fun ε : ℝ => ∫ x in ε..1, quot α β σ L x) := by
    have h1 : Continuous (fun ε : ℝ => ∫ x in (1:ℝ)..ε, quot α β σ L x) :=
      intervalIntegral.continuous_primitive (fun a b => hq.intervalIntegrable a b) 1
    have h2 : (fun ε : ℝ => ∫ x in ε..1, quot α β σ L x) =
        fun ε : ℝ => -∫ x in (1:ℝ)..ε, quot α β σ L x := by
      funext ε; exact intervalIntegral.integral_symm _ _
    rw [h2]; exact h1.neg
  have hlim : Tendsto (fun ε : ℝ => (∫ x in ε..1, quot α β σ L x) +
      ∫ x in Ioi 1, integrandOne α β σ L x) (𝓝[>] 0)
      (𝓝 ((∫ x in (0:ℝ)..1, quot α β σ L x) + ∫ x in Ioi 1, integrandOne α β σ L x)) :=
    ((hprim.tendsto 0).mono_left nhdsWithin_le_nhds).add_const _
  refine hlim.congr' ?_
  have hmem : Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT one_pos
  filter_upwards [hmem] with ε hε
  exact (truncated_eq α β σ L ε hσ hL hε.1 hε.2).symm

/-- Part 2 (c). -/
lemma im_integrable (α β σ L : ℝ) (hσ : 0 < σ) (hL : 0 < L) :
    IntegrableOn (fun x : ℝ => (integrandOne α β σ L x).im) (Ioi 0) := by
  have hq := quot_continuous α β σ L
  have hsplit : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hqi : IntegrableOn (fun x : ℝ => (quot α β σ L x).im) (Ioc 0 1) :=
      ((hq.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self).im
    refine hqi.congr_fun ?_ measurableSet_Ioc
    intro x hx
    simp only
    rw [integrand_split α β σ L hx.1.ne', Complex.add_im, ← Complex.ofReal_mul,
      Complex.ofReal_im, add_zero]
  · exact (integrable_tail α β σ L 1 hσ hL one_pos).im

end OMA.Pf_mo_143126

theorem OMA.solution : type_of% @OMA.S_mo_143126.main := by
  intro α β σ L hσ
  refine ⟨fun δ hδ => OMA.Pf_mo_143126.not_integrable_near_zero α β σ L δ hδ, fun hL => ?_⟩
  exact ⟨fun ε hε => OMA.Pf_mo_143126.integrable_tail α β σ L ε hσ hL hε,
    ⟨_, OMA.Pf_mo_143126.truncated_tendsto α β σ L hσ hL⟩,
    OMA.Pf_mo_143126.im_integrable α β σ L hσ hL⟩
