import OMAStatements.S_mo_208591
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Filter Topology Set Real

theorem x212f_int (s c : ℝ) (hs1 : s < 1) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (-s) * Real.exp (-(c * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -s) (b := c) (by linarith)
    one_pos hc
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

theorem x212f_val (s c : ℝ) (hs1 : s < 1) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t ^ (-s) * Real.exp (-(c * t)) = (1 / c) ^ (1 - s) * Real.Gamma (1 - s) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - s) (r := c) (by linarith) hc
  rw [← h]
  congr 1; funext t; congr 2; ring

theorem x212f_part1 (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (lam : ℝ) (hl : 0 ≤ lam) :
    (1 + lam) ^ s - 1 =
      (s / Real.Gamma (1 - s)) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 - Real.exp (-t * lam)) * t ^ (-1 - s) := by
  set c := 1 + lam with hcdef
  have hc : 0 < c := by linarith
  set u : ℝ → ℝ := fun t => Real.exp (-t) - Real.exp (-(c * t)) with hu
  set u' : ℝ → ℝ := fun t => -Real.exp (-t) + c * Real.exp (-(c * t)) with hu'
  set v : ℝ → ℝ := fun t => -(t ^ (-s)) / s with hv
  set v' : ℝ → ℝ := fun t => t ^ (-1 - s) with hv'
  have e1 : (fun t : ℝ => Real.exp (-t) * (1 - Real.exp (-t * lam)) * t ^ (-1 - s)) =
      fun t => u t * v' t := by
    funext t
    simp only [hu, hv']
    have : Real.exp (-(c * t)) = Real.exp (-t) * Real.exp (-t * lam) := by
      rw [← Real.exp_add]; congr 1; rw [hcdef]; ring
    rw [this]; ring
  have hderu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x := by
    intro x _
    have h1 := (hasDerivAt_neg x).exp
    have h2 := (((hasDerivAt_id' x).const_mul c).neg).exp
    have h3 := h1.sub h2
    refine (h3.congr_deriv ?_)
    simp only [hu', Pi.neg_apply]; ring_nf
  have hderv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
    intro x hx
    have h1 := (Real.hasDerivAt_rpow_const (x := x) (p := -s) (Or.inl (ne_of_gt hx))).neg.div_const s
    refine h1.congr_deriv ?_
    simp only [hv']
    have : -s - 1 = -1 - s := by ring
    rw [this]; field_simp
  have hbound0 : ∀ t : ℝ, 0 < t → 0 ≤ u t ∧ u t ≤ lam * t * Real.exp (-t) ∧ u t ≤ Real.exp (-t) := by
    intro t ht
    have ex : Real.exp (-(c * t)) = Real.exp (-t) * Real.exp (-(lam * t)) := by
      rw [← Real.exp_add]; congr 1; rw [hcdef]; ring
    have h1 : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 1 - lam * t ≤ Real.exp (-(lam * t)) := by
      have := Real.add_one_le_exp (-(lam * t)); linarith
    have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h4 := Real.exp_pos (-t)
    have h5 := Real.exp_pos (-(lam * t))
    simp only [hu, ex]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hint1 := x212f_int s 1 hs1 one_pos
  have hintc := x212f_int s c hs1 hc
  have e2 : (fun t => u' t * v t) = fun t =>
      (1 / s) * (t ^ (-s) * Real.exp (-(1 * t))) - (c / s) * (t ^ (-s) * Real.exp (-(c * t))) := by
    funext t; simp only [hu', hv, one_mul]; field_simp; ring
  have hu'v : IntegrableOn (u' * v) (Ioi 0) := by
    rw [Pi.mul_def, e2]
    exact (hint1.const_mul _).sub (hintc.const_mul _)
  have huv' : IntegrableOn (u * v') (Ioi 0) := by
    rw [Pi.mul_def]
    refine Integrable.mono' (hint1.const_mul (lam)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul (by fun_prop) ?_
      exact Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hx))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
      obtain ⟨b1, b2, _⟩ := hbound0 t ht
      have hp : 0 ≤ t ^ (-1 - s) := Real.rpow_nonneg (le_of_lt ht) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg b1 hp)]
      have : t * t ^ (-1 - s) = t ^ (-s) := by
        rw [← Real.rpow_one_add' (le_of_lt ht) (by ring_nf; linarith)]; ring_nf
      have hexp : Real.exp (-(1 * t)) = Real.exp (-t) := by rw [one_mul]
      calc u t * t ^ (-1 - s) ≤ lam * t * Real.exp (-t) * t ^ (-1 - s) :=
            mul_le_mul_of_nonneg_right b2 hp
        _ = lam * (t ^ (-s) * Real.exp (-(1 * t))) := by
          rw [hexp, ← this]; ring
  have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => (lam / s) * t ^ (1 - s)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (1 - s) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at h
      have h2 := (h.const_mul (lam / s)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [mul_zero] at h2; exact h2
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨b1, b2, _⟩ := hbound0 t ht
    have hp : 0 ≤ t ^ (-s) := Real.rpow_nonneg (le_of_lt ht) _
    have hp' : t * t ^ (-s) = t ^ (1 - s) := by
      rw [← Real.rpow_one_add' (le_of_lt ht) (by linarith)]; ring_nf
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show (0:ℝ) < t from ht])
    rw [Pi.mul_apply, Real.norm_eq_abs, hv]
    simp only
    rw [abs_mul, abs_of_nonneg b1, abs_div, abs_neg, abs_of_nonneg hp, abs_of_pos hs0, ← hp']
    have : u t ≤ lam * t := by
      have := mul_le_mul_of_nonneg_left he (mul_nonneg hl (le_of_lt ht))
      linarith
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hsi : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
    calc u t * (t ^ (-s) * s⁻¹) ≤ lam * t * (t ^ (-s) * s⁻¹) :=
          mul_le_mul_of_nonneg_right this (mul_nonneg hp hsi)
      _ = lam * s⁻¹ * (t * t ^ (-s)) := by ring
  have hinf : Tendsto (u * v) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => Real.exp (-t) / s) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.div_const s
      rw [zero_div] at this; exact this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    obtain ⟨b1, _, b3⟩ := hbound0 t ht0
    have hp : 0 ≤ t ^ (-s) := Real.rpow_nonneg (le_of_lt ht0) _
    have hp1 : t ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
    rw [Pi.mul_apply, Real.norm_eq_abs, hv]
    simp only
    rw [abs_mul, abs_of_nonneg b1, abs_div, abs_neg, abs_of_nonneg hp, abs_of_pos hs0,
      mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hs0.le
    calc u t * t ^ (-s) ≤ Real.exp (-t) * 1 := mul_le_mul b3 hp1 hp (Real.exp_pos _).le
      _ = Real.exp (-t) := mul_one _
  have ibp := integral_Ioi_mul_deriv_eq_deriv_mul hderu hderv huv' hu'v hzero hinf
  rw [e1, ibp, e2, integral_sub (hint1.const_mul _) (hintc.const_mul _), integral_const_mul,
    integral_const_mul, x212f_val s 1 hs1 one_pos, x212f_val s c hs1 hc]
  have hG : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (by linarith)
  have hc1 : (1 / c) ^ (1 - s) = c ^ s / c := by
    rw [Real.div_rpow zero_le_one hc.le, Real.one_rpow, Real.rpow_sub hc, Real.rpow_one]
    field_simp
  rw [hc1, div_one, Real.one_rpow]
  field_simp
  ring

theorem x212f_part2 (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (M : ℝ) (Ef EfStar : ℝ → ℝ)
    (h : ∀ t ∈ Set.Ioi (0 : ℝ), Ef t ≤ EfStar t)
    (h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * (M - Ef t) * t ^ (-1 - s)) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * (M - EfStar t) * t ^ (-1 - s)) (Set.Ioi 0)) :
    M + (s / Real.Gamma (1 - s)) *
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (M - EfStar t) * t ^ (-1 - s)) ≤
      M + (s / Real.Gamma (1 - s)) *
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (M - Ef t) * t ^ (-1 - s)) := by
  have hG : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (by linarith)
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (div_nonneg hs0.le hG.le)) M
  refine setIntegral_mono_on h2 h1 measurableSet_Ioi fun t ht => ?_
  have := h t ht
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
    (Real.rpow_nonneg (le_of_lt ht) _)

theorem OMA.solution : type_of% @OMA.S_mo_208591.main := by
  intro s hs0 hs1
  exact ⟨fun lam hl => x212f_part1 s hs0 hs1 lam hl,
    fun M Ef EfStar h h1 h2 => x212f_part2 s hs0 hs1 M Ef EfStar h h1 h2⟩
