import OMAStatements.S_mo_139265_c2
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set OMA.S_mo_139265_c2

private lemma abel_sq (K : ℝ → ℝ) (w : ℝ) :
    (∫ r : ℝ, K (r^2 + w)) = abel K w := by
  have him : (fun r : ℝ => r^2 + w) '' Ioi 0 = Ioi w := by
    ext a
    constructor
    · rintro ⟨r, hr, rfl⟩
      change 0 < r at hr
      change w < r^2 + w
      exact lt_add_of_pos_left _ (sq_pos_of_pos hr)
    · intro ha
      have h : 0 < a - w := sub_pos.mpr ha
      exact ⟨Real.sqrt (a - w), Real.sqrt_pos.mpr h, by simp only [Real.sq_sqrt h.le, sub_add_cancel]⟩
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x => x^2 + w) (2*r) (Ioi 0) r := by
    intro r _
    simpa using (((hasDerivAt_id' r).pow 2).add_const w).hasDerivWithinAt (s := Ioi 0)
  have hm : MonotoneOn (fun r : ℝ => r^2 + w) (Ioi 0) :=
    fun _ ha _ _ h => add_le_add_left (pow_le_pow_left₀ (le_of_lt ha) h 2) _
  have he := integral_comp_abs (f := fun r : ℝ => K (r^2 + w))
  simp only [sq_abs] at he
  unfold abel
  rw [he, ← him, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  simp only [smul_eq_mul, add_sub_cancel_right, Real.sqrt_sq hr.le]
  field_simp

private lemma horizontal (K : ℝ → ℝ) (x y t : ℝ) (hy : 0 < y) :
    (∫ u : ℝ, K (((u - x)^2 + (y * Real.exp t - y)^2) / (y * (y * Real.exp t)))) =
    (y * Real.exp (t / 2)) * abel K (Real.exp t + Real.exp (-t) - 2) := by
  let D := y * Real.exp (t / 2)
  let w := Real.exp t + Real.exp (-t) - 2
  have hp : 0 < D := mul_pos hy (Real.exp_pos _)
  have hsq : D^2 = y * (y * Real.exp t) := by
    unfold D
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    ring
  have he (u : ℝ) : ((u - x)^2 + (y * Real.exp t - y)^2) / (y * (y * Real.exp t)) =
      ((u + -x) / D)^2 + w := by
    unfold w
    rw [div_pow, hsq, Real.exp_neg]
    field_simp [hy.ne', (Real.exp_pos t).ne']
    ring
  simp_rw [he]
  rw [integral_add_right_eq_self (fun a : ℝ => K ((a / D)^2 + w)) (-x),
      Measure.integral_comp_div (fun r => K (r^2 + w)) D, abs_of_pos hp, smul_eq_mul, abel_sq]

private lemma subst_slice (K : ℝ → ℝ) (s : ℂ) (x y t : ℝ) (hy : 0 < y) :
    |y * Real.exp t| • slice K s x y (y * Real.exp t) = height s y * profile K s t := by
  have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp : 0 < y * Real.exp t := mul_pos hy (Real.exp_pos t)
  have he : (Real.exp t : ℂ) = Complex.exp ((t : ℂ) / 2) ^ 2 := by
    rw [Complex.ofReal_exp, sq, ← Complex.exp_add, add_halves]
  unfold slice height profile
  rw [abs_of_pos hp, Complex.real_smul, integral_div, integral_mul_const, integral_complex_ofReal,
    horizontal K x y t hy, Real.log_mul hy.ne' (Real.exp_pos t).ne', Real.log_exp,
    Complex.ofReal_add, mul_add, Complex.exp_add, sub_mul, Complex.exp_sub,
    show (1 / 2 : ℂ) * (t : ℂ) = t / 2 by ring]
  simp only [Complex.ofReal_mul, he]
  rw [Complex.ofReal_exp (t / 2), Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [Complex.exp_ne_zero]

private lemma action (K : ℝ → ℝ) (s : ℂ) (x y : ℝ) (hy : 0 < y) :
    (IntegrableOn (slice K s x y) (Ioi 0) ↔ Integrable (profile K s)) ∧
    (∫ v in Ioi 0, slice K s x y v) = height s y * multiplier K s := by
  let f := fun t => y * Real.exp t
  have him : f '' univ = Ioi 0 := by
    ext v
    constructor
    · rintro ⟨t, _, rfl⟩
      exact mul_pos hy (Real.exp_pos _)
    · intro hv
      exact ⟨Real.log (v / y), mem_univ _, by
        unfold f
        rw [Real.exp_log (div_pos hv hy), mul_div_cancel₀ _ hy.ne']⟩
  have hd : ∀ t ∈ univ, HasDerivWithinAt f (f t) univ t :=
    fun t _ => ((Real.hasDerivAt_exp t).const_mul y).hasDerivWithinAt
  have hi : InjOn f univ :=
    fun _ _ _ _ h => Real.exp_injective (mul_left_cancel₀ hy.ne' h)
  have hs (t : ℝ) : |f t| • slice K s x y (f t) = height s y * profile K s t :=
    subst_slice K s x y t hy
  have hu : IsUnit (height s y) := isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)
  rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hi,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi]
  simp only [hs, integrableOn_univ, integrable_const_mul_iff hu, setIntegral_univ,
    integral_const_mul, multiplier, iff_self, and_self, and_true, true_and]

theorem OMA.solution : type_of% @OMA.S_mo_139265_c2.main := by
  intro K s
  refine ⟨?_, ?_, fun x y hy => action K s x y hy⟩
  · unfold multiplier
    conv_rhs => rw [← integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards with t
    unfold profile
    rw [neg_neg, add_comm (Real.exp (-t)), Complex.ofReal_neg,
      show (1 - s - 1 / 2) * (t : ℂ) = (s - 1 / 2) * -(t : ℂ) by ring]
  · simpa [height] using (action K s 0 1 one_pos).2.symm
