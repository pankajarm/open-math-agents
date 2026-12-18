import OMAStatements.S_mo_372018

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_372018

-- ============================================================================
-- Part 1: Translation identity for `transform`
-- ============================================================================

private lemma part1_proof (ψ : Space → ℂ) (ξ : Space) (t b : ℝ) :
    Complex.exp ((t * radius ξ : ℝ) * Complex.I) *
      transform (fun x => ψ (x - (b, 0, t))) ξ = phase ξ t b * transform ψ ξ := by
  unfold transform phase
  have hshift :
      (∫ x : Space, Complex.exp (-(x.1 * ξ.1 + x.2.1 * ξ.2.1 + x.2.2 * ξ.2.2 : ℝ) * Complex.I) *
        ψ (x - (b, 0, t))) =
      ∫ y : Space, Complex.exp (-((y.1 + b) * ξ.1 + y.2.1 * ξ.2.1 + (y.2.2 + t) * ξ.2.2 : ℝ) * Complex.I) *
        ψ y := by
    have hmp : MeasurePreserving (fun x : Space => x - (b, 0, t)) volume volume :=
      (measurePreserving_sub_right volume b).prod
        ((measurePreserving_sub_right volume 0).prod (measurePreserving_sub_right volume t))
    have h := hmp.integral_comp (MeasurableEquiv.subRight (b, 0, t)).measurableEmbedding
      (fun y : Space => Complex.exp (-((y.1 + b) * ξ.1 + y.2.1 * ξ.2.1 + (y.2.2 + t) * ξ.2.2 : ℝ) * Complex.I) * ψ y)
    rw [← h]
    congr 1; ext x
    simp only [Prod.fst_sub, Prod.snd_sub, sub_add_cancel, sub_zero]
  rw [hshift]
  have hfactor : ∀ y : Space,
      Complex.exp (-((y.1 + b) * ξ.1 + y.2.1 * ξ.2.1 + (y.2.2 + t) * ξ.2.2 : ℝ) * Complex.I) * ψ y =
      Complex.exp (-(b * ξ.1 + t * ξ.2.2 : ℝ) * Complex.I) *
        (Complex.exp (-(y.1 * ξ.1 + y.2.1 * ξ.2.1 + y.2.2 * ξ.2.2 : ℝ) * Complex.I) * ψ y) := by
    intro y
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hfactor]
  rw [integral_const_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

-- ============================================================================
-- Part 2: Closed-form evaluation of `kernel ξ` for `ξ.1 ≠ 0`
-- ============================================================================

private lemma integral_exp_Ioi_re {a b : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Set.Ioi 0, Complex.exp (((-a : ℂ) + (b : ℂ) * Complex.I) * t)).re =
      a / (a ^ 2 + b ^ 2) := by
  have hre : ((-a : ℂ) + (b : ℂ) * Complex.I).re < 0 := by
    simp [ha]
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div]
  rw [Complex.neg_re, one_div, Complex.inv_re]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.normSq_apply, Complex.add_im, Complex.neg_im, Complex.mul_im, neg_zero, zero_add]
  ring

private lemma part2_proof (ξ : Space) (hξ : ξ.1 ≠ 0) :
    kernel ξ = (ξ.1 ^ 2 / 2) / ((ξ.1 ^ 2 / 2) ^ 2 + (radius ξ - ξ.2.2) ^ 2) := by
  unfold kernel phase
  have hinner : ∀ t : ℝ, t ∈ Set.Ioi (0 : ℝ) →
      (∫ b : ℝ, Complex.exp (((t * (radius ξ - ξ.2.2) - b * ξ.1 : ℝ) : ℂ) * Complex.I)
        ∂gaussianReal 0 t.toNNReal) =
      Complex.exp (((-(ξ.1 ^ 2 / 2 : ℝ) : ℂ) + ((radius ξ - ξ.2.2 : ℝ) : ℂ) * Complex.I) * t) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hsplit : ∀ b : ℝ,
        Complex.exp (((t * (radius ξ - ξ.2.2) - b * ξ.1 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t * (radius ξ - ξ.2.2) : ℝ) * Complex.I) *
          Complex.exp (((-ξ.1) * b : ℝ) * Complex.I) := by
      intro b
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    have hcf : (∫ b : ℝ, Complex.exp (((-ξ.1) * b : ℝ) * Complex.I) ∂gaussianReal 0 t.toNNReal) =
        Complex.exp (-(t * ξ.1 ^ 2 / 2 : ℝ)) := by
      have h := charFun_gaussianReal (μ := 0) (v := t.toNNReal) (-ξ.1)
      rw [charFun_apply_real] at h
      have hconv : (∫ x : ℝ, Complex.exp (((-ξ.1) * x : ℝ) * Complex.I) ∂gaussianReal 0 t.toNNReal) =
          ∫ x : ℝ, Complex.exp ((-ξ.1 : ℝ) * x * Complex.I) ∂gaussianReal 0 t.toNNReal := by
        congr 1; ext x; push_cast; rfl
      rw [hconv, h]
      congr 1
      simp only [Complex.ofReal_zero, Real.coe_toNNReal t ht0]
      push_cast; ring
    rw [hcf, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have ha : 0 < ξ.1 ^ 2 / 2 := by positivity
  exact integral_exp_Ioi_re ha

-- ============================================================================
-- Part 3: Lower bound `(2 / 5) * log (1 / δ) ≤ ∫ r in δ..1, r * kernel (r, a*r, z)`
-- ============================================================================

private lemma part3_proof (a z δ : ℝ) (ha : |a| ≤ 1) (hz : 1 ≤ z) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (2 / 5) * Real.log (1 / δ) ≤ ∫ r in δ..1, r * kernel (r, a * r, z) := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha]
  -- Pointwise lower bound on [δ, 1]
  have hpt : ∀ r ∈ Set.Icc δ 1, (2 / 5) * r⁻¹ ≤ r * kernel (r, a * r, z) := by
    intro r ⟨hδr, hr1⟩
    have hr0 : 0 < r := lt_of_lt_of_le hδ0 hδr
    rw [part2_proof (r, a * r, z) (ne_of_gt hr0)]
    dsimp only
    -- Bound 0 ≤ radius (r, a*r, z) - z ≤ r^2
    have hrad_ge : z ≤ radius (r, a * r, z) := by
      unfold radius
      have h1 : z ^ 2 ≤ r ^ 2 + (a * r) ^ 2 + z ^ 2 := by linarith [sq_nonneg r, sq_nonneg (a * r)]
      calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2) := Real.sqrt_le_sqrt h1
    have hrad_le : radius (r, a * r, z) - z ≤ r ^ 2 := by
      unfold radius
      have hsq : r ^ 2 + (a * r) ^ 2 + z ^ 2 ≤ (z + r ^ 2) ^ 2 := by
        have h1 : (a * r) ^ 2 ≤ r ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg r]
        nlinarith [sq_nonneg (r ^ 2)]
      have hle : Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2) ≤ z + r ^ 2 := by
        calc Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2)
            ≤ Real.sqrt ((z + r ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = z + r ^ 2 := Real.sqrt_sq (by positivity)
      linarith
    have hdiff_sq : (radius (r, a * r, z) - z) ^ 2 ≤ r ^ 4 := by
      have h0 : 0 ≤ radius (r, a * r, z) - z := by linarith
      nlinarith
    have hden_pos : 0 < (r ^ 2 / 2) ^ 2 + (radius (r, a * r, z) - z) ^ 2 := by positivity
    have hden_le : (r ^ 2 / 2) ^ 2 + (radius (r, a * r, z) - z) ^ 2 ≤ (5 / 4) * r ^ 4 := by
      linarith
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    calc (2 / 5) * r⁻¹ * ((r ^ 2 / 2) ^ 2 + (radius (r, a * r, z) - z) ^ 2)
        ≤ (2 / 5) * r⁻¹ * ((5 / 4) * r ^ 4) := by
          gcongr
      _ = r * (r ^ 2 / 2) := by
          field_simp [ne_of_gt hr0]
          ring
  -- Continuity of both sides on [δ, 1]
  have hcont_lhs : ContinuousOn (fun r : ℝ => (2 / 5) * r⁻¹) (Set.uIcc δ 1) := by
    rw [Set.uIcc_of_le hδ1]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun r hr => ne_of_gt (lt_of_lt_of_le hδ0 hr.1))
  have hcont_rhs : ContinuousOn (fun r : ℝ => r * kernel (r, a * r, z)) (Set.uIcc δ 1) := by
    rw [Set.uIcc_of_le hδ1]
    have hcongr : Set.EqOn (fun r : ℝ => r * kernel (r, a * r, z))
        (fun r : ℝ => r * ((r ^ 2 / 2) / ((r ^ 2 / 2) ^ 2 + (radius (r, a * r, z) - z) ^ 2)))
        (Set.Icc δ 1) := by
      intro r hr
      dsimp only
      rw [part2_proof (r, a * r, z) (ne_of_gt (lt_of_lt_of_le hδ0 hr.1))]
    refine ContinuousOn.congr ?_ hcongr
    have hrad_cont : Continuous (fun r : ℝ => radius (r, a * r, z)) := by
      unfold radius; fun_prop
    refine continuousOn_id.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hδ0 hr.1
    positivity
  have hint_mono : (∫ r in δ..1, (2 / 5) * r⁻¹) ≤ ∫ r in δ..1, r * kernel (r, a * r, z) :=
    intervalIntegral.integral_mono_on hδ1 hcont_lhs.intervalIntegrable hcont_rhs.intervalIntegrable hpt
  calc (2 / 5) * Real.log (1 / δ)
      = (2 / 5) * (∫ r in δ..1, r⁻¹) := by
        rw [integral_inv_of_pos hδ0 zero_lt_one]
    _ = ∫ r in δ..1, (2 / 5) * r⁻¹ := (intervalIntegral.integral_const_mul (2 / 5) _).symm
    _ ≤ ∫ r in δ..1, r * kernel (r, a * r, z) := hint_mono

-- ============================================================================
-- Part 4: Upper bound `∫ r in δ..1, r * deterministic ε (r, a*r, z) ≤ 2 * z + 1`
-- ============================================================================

private lemma deterministic_eq (ε : ℝ) (hε : 0 < ε) (ξ : Space) :
    deterministic ε ξ = ε / (ε ^ 2 + (radius ξ - ξ.2.2) ^ 2) := by
  unfold deterministic phase
  have hcongr : ∀ t : ℝ, t ∈ Set.Ioi (0 : ℝ) →
      Complex.exp (-(ε : ℂ) * t) * Complex.exp (((t * (radius ξ - ξ.2.2) - 0 * ξ.1 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-ε : ℂ) + ((radius ξ - ξ.2.2 : ℝ) : ℂ) * Complex.I) * t) := by
    intro t _
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact integral_exp_Ioi_re hε

private lemma part4_proof (a z δ ε : ℝ) (ha : |a| ≤ 1) (hz : 1 ≤ z)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    (∫ r in δ..1, r * deterministic ε (r, a * r, z)) ≤ 2 * z + 1 := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha]
  let ω : ℝ → ℝ := fun r => radius (r, a * r, z) - z
  let ω' : ℝ → ℝ := fun r => (1 + a ^ 2) * r / radius (r, a * r, z)
  have hrad_pos : ∀ r : ℝ, 0 < radius (r, a * r, z) := by
    intro r; unfold radius
    exact Real.sqrt_pos.mpr (by positivity)
  have hrad_deriv : ∀ r : ℝ, HasDerivAt ω (ω' r) r := by
    intro r
    have hinner : HasDerivAt (fun x : ℝ => x ^ 2 + (a * x) ^ 2 + z ^ 2) (2 * (1 + a ^ 2) * r) r := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have h2 : HasDerivAt (fun x : ℝ => (a * x) ^ 2) (2 * a ^ 2 * r) r := by
        have := ((hasDerivAt_id r).const_mul a).pow 2
        refine this.congr_deriv ?_; simp; ring
      have h3 := (h1.add h2).add (hasDerivAt_const r (z ^ 2))
      refine h3.congr_deriv ?_; ring
    have hpos : r ^ 2 + (a * r) ^ 2 + z ^ 2 ≠ 0 := by positivity
    have hsqrt := hinner.sqrt hpos
    have hsub := hsqrt.sub (hasDerivAt_const r z)
    refine hsub.congr_deriv ?_
    dsimp only [ω', radius]
    field_simp [ne_of_gt (hrad_pos r)]
    ring
  have harctan_deriv : ∀ r : ℝ,
      HasDerivAt (fun x => Real.arctan (ω x / ε)) (ω' r * (ε / (ε ^ 2 + ω r ^ 2))) r := by
    intro r
    have h1 := ((hrad_deriv r).div_const ε).arctan
    convert h1 using 1
    field_simp [ne_of_gt hε]
  -- Pointwise upper bound on [δ, 1]: r * det ≤ (z + 3/4) * ω'(r) * ε / (ε^2 + ω(r)^2)
  have hpt : ∀ r ∈ Set.Icc δ 1,
      r * deterministic ε (r, a * r, z) ≤ (z + 3 / 4) * (ω' r * (ε / (ε ^ 2 + ω r ^ 2))) := by
    intro r ⟨hδr, hr1⟩
    have hr0 : 0 < r := lt_of_lt_of_le hδ0 hδr
    rw [deterministic_eq ε hε (r, a * r, z)]
    have hfac_nonneg : 0 ≤ ε / (ε ^ 2 + ω r ^ 2) := by positivity
    have hrad_le : radius (r, a * r, z) ≤ (z + 3 / 4) * (1 + a ^ 2) := by
      have h1 : radius (r, a * r, z) ≤ z + 3 / 4 := by
        unfold radius
        have hsq : r ^ 2 + (a * r) ^ 2 + z ^ 2 ≤ (z + 3 / 4) ^ 2 := by
          have hr2 : r ^ 2 ≤ 1 := by nlinarith
          have har2 : (a * r) ^ 2 ≤ 1 := by rw [mul_pow]; nlinarith [sq_nonneg r]
          nlinarith
        calc Real.sqrt (r ^ 2 + (a * r) ^ 2 + z ^ 2)
            ≤ Real.sqrt ((z + 3 / 4) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = z + 3 / 4 := Real.sqrt_sq (by linarith)
      have h1a : 1 ≤ 1 + a ^ 2 := by linarith [sq_nonneg a]
      nlinarith
    have hr_le : r ≤ (z + 3 / 4) * ω' r := by
      dsimp only [ω']
      rw [mul_div_assoc', le_div_iff₀ (hrad_pos r)]
      nlinarith
    calc r * (ε / (ε ^ 2 + (radius (r, a * r, z) - z) ^ 2))
        = r * (ε / (ε ^ 2 + ω r ^ 2)) := rfl
      _ ≤ ((z + 3 / 4) * ω' r) * (ε / (ε ^ 2 + ω r ^ 2)) :=
          mul_le_mul_of_nonneg_right hr_le hfac_nonneg
      _ = (z + 3 / 4) * (ω' r * (ε / (ε ^ 2 + ω r ^ 2))) := mul_assoc _ _ _
  -- Continuity of both sides on [δ, 1]
  have hrad_cont : Continuous (fun r : ℝ => radius (r, a * r, z)) := by
    unfold radius; fun_prop
  have hcont_lhs : ContinuousOn (fun r : ℝ => r * deterministic ε (r, a * r, z)) (Set.uIcc δ 1) := by
    have hcongr : Set.EqOn (fun r : ℝ => r * deterministic ε (r, a * r, z))
        (fun r : ℝ => r * (ε / (ε ^ 2 + ω r ^ 2))) (Set.uIcc δ 1) := fun r _ => by
      dsimp only
      rw [deterministic_eq ε hε (r, a * r, z)]
    refine ContinuousOn.congr ?_ hcongr
    refine continuousOn_id.mul (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
    intro r _; positivity
  have hcont_rhs_base : ContinuousOn (fun r : ℝ => ω' r * (ε / (ε ^ 2 + ω r ^ 2))) (Set.uIcc δ 1) := by
    refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) hrad_cont.continuousOn (fun r _ => ne_of_gt (hrad_pos r)))
      (ContinuousOn.div continuousOn_const (by fun_prop) (fun r _ => by positivity))
  have hcont_rhs : ContinuousOn (fun r : ℝ => (z + 3 / 4) * (ω' r * (ε / (ε ^ 2 + ω r ^ 2)))) (Set.uIcc δ 1) :=
    continuousOn_const.mul hcont_rhs_base
  have hint_mono : (∫ r in δ..1, r * deterministic ε (r, a * r, z)) ≤
      ∫ r in δ..1, (z + 3 / 4) * (ω' r * (ε / (ε ^ 2 + ω r ^ 2))) :=
    intervalIntegral.integral_mono_on hδ1 hcont_lhs.intervalIntegrable hcont_rhs.intervalIntegrable hpt
  have hftc : (∫ r in δ..1, ω' r * (ε / (ε ^ 2 + ω r ^ 2))) =
      Real.arctan (ω 1 / ε) - Real.arctan (ω δ / ε) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => harctan_deriv r) hcont_rhs_base.intervalIntegrable
  have hωδ_nonneg : 0 ≤ ω δ := by
    dsimp only [ω, radius]
    have h1 : z ^ 2 ≤ δ ^ 2 + (a * δ) ^ 2 + z ^ 2 := by linarith [sq_nonneg δ, sq_nonneg (a * δ)]
    have h2 : z ≤ Real.sqrt (δ ^ 2 + (a * δ) ^ 2 + z ^ 2) := by
      calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (δ ^ 2 + (a * δ) ^ 2 + z ^ 2) := Real.sqrt_le_sqrt h1
    linarith
  have harctan_le : Real.arctan (ω 1 / ε) - Real.arctan (ω δ / ε) ≤ Real.pi / 2 := by
    have h1 : Real.arctan (ω 1 / ε) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have h2 : 0 ≤ Real.arctan (ω δ / ε) := by
      rw [← Real.arctan_zero]
      exact Real.arctan_mono (div_nonneg hωδ_nonneg (le_of_lt hε))
    linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  calc (∫ r in δ..1, r * deterministic ε (r, a * r, z))
      ≤ ∫ r in δ..1, (z + 3 / 4) * (ω' r * (ε / (ε ^ 2 + ω r ^ 2))) := hint_mono
    _ = (z + 3 / 4) * ∫ r in δ..1, ω' r * (ε / (ε ^ 2 + ω r ^ 2)) :=
        intervalIntegral.integral_const_mul _ _
    _ = (z + 3 / 4) * (Real.arctan (ω 1 / ε) - Real.arctan (ω δ / ε)) := by rw [hftc]
    _ ≤ (z + 3 / 4) * (Real.pi / 2) := by gcongr
    _ ≤ 2 * z + 1 := by nlinarith

end OMA.S_mo_372018

theorem OMA.solution : type_of% @OMA.S_mo_372018.main :=
  ⟨OMA.S_mo_372018.part1_proof,
   OMA.S_mo_372018.part2_proof,
   OMA.S_mo_372018.part3_proof,
   OMA.S_mo_372018.part4_proof⟩
