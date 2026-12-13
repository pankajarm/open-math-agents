import OMAStatements.S_mo_157686
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212C
open MeasureTheory Set

lemma momInt (lam : ℝ) (hl : 0 < lam) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-lam * t)) (Ioi (0 : ℝ)) volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := lam)
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) one_pos hl
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one]

lemma momVal (lam : ℝ) (hl : 0 < lam) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-lam * t)) = (n.factorial : ℝ) / lam ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := lam)
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hl
  have e : (∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-lam * t)) =
      ∫ t in Ioi (0 : ℝ), t ^ ((n : ℝ) + 1 - 1) * Real.exp (-(lam * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [e, h, Real.Gamma_nat_eq_factorial]
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [div_pow, one_pow]; ring

lemma part1 : ¬ IntegrableOn (fun x : ℝ => Real.exp (-x) / x) (Ioi (0 : ℝ)) volume := by
  intro h
  have h1 : IntegrableOn (fun x : ℝ => Real.exp 1 * (Real.exp (-x) / x)) (Ioc (0 : ℝ) 1) volume :=
    (h.mono_set Ioc_subset_Ioi_self).const_mul _
  have h2 : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc (0 : ℝ) 1) volume := by
    refine h1.mono' (measurable_inv.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0)]
    have : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith [hx.2])
    have e1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    rw [mul_div_assoc', le_div_iff₀ hx0, inv_mul_cancel₀ hx0.ne']
    nlinarith [Real.exp_pos 1]
  have h3 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h2
  rw [intervalIntegrable_inv_iff] at h3
  rcases h3 with h3 | h3
  · norm_num at h3
  · exact h3 (by simp)

theorem sol : type_of% @OMA.S_mo_157686.main := by
  refine ⟨part1, fun lam hl => ?_⟩
  have i0 := momInt lam hl 0
  have i1 := momInt lam hl 1
  have i2 := momInt lam hl 2
  have v0 := momVal lam hl 0
  have v1 := momVal lam hl 1
  have v2 := momVal lam hl 2
  simp only [pow_zero, one_mul, pow_one] at i0 i1 v0 v1
  have f0 : (fun t : ℝ => lam * Real.exp (-lam * t)) =
      fun t => lam * Real.exp (-lam * t) := rfl
  have f1 : (fun t : ℝ => t * (lam * Real.exp (-lam * t))) =
      fun t => lam * (t * Real.exp (-lam * t)) := by ext t; ring
  have f2 : (fun t : ℝ => (t - 1 / lam) ^ 2 * (lam * Real.exp (-lam * t))) =
      fun t => (lam * (t ^ 2 * Real.exp (-lam * t)) - 2 * (t * Real.exp (-lam * t))) +
        (1 / lam) * Real.exp (-lam * t) := by
    ext t; field_simp; ring
  have ha : Integrable (fun t : ℝ => lam * (t ^ 2 * Real.exp (-lam * t)))
      (volume.restrict (Ioi (0 : ℝ))) := i2.const_mul lam
  have hb : Integrable (fun t : ℝ => 2 * (t * Real.exp (-lam * t)))
      (volume.restrict (Ioi (0 : ℝ))) := i1.const_mul 2
  have hc : Integrable (fun t : ℝ => 1 / lam * Real.exp (-lam * t))
      (volume.restrict (Ioi (0 : ℝ))) := i0.const_mul _
  have hab : Integrable (fun t : ℝ => lam * (t ^ 2 * Real.exp (-lam * t)) -
      2 * (t * Real.exp (-lam * t))) (volume.restrict (Ioi (0 : ℝ))) := ha.sub hb
  have j0 : IntegrableOn (fun t : ℝ => lam * Real.exp (-lam * t)) (Ioi (0 : ℝ)) volume :=
    i0.const_mul lam
  have j1 : IntegrableOn (fun t : ℝ => t * (lam * Real.exp (-lam * t))) (Ioi (0 : ℝ)) volume := by
    rw [f1]; exact i1.const_mul lam
  have j2 : IntegrableOn (fun t : ℝ => (t - 1 / lam) ^ 2 * (lam * Real.exp (-lam * t)))
      (Ioi (0 : ℝ)) volume := by
    rw [f2]; exact hab.add hc
  refine ⟨j0, ?_, j1, ?_, j2, ?_⟩
  · rw [integral_const_mul, v0]; field_simp; simp
  · rw [f1, integral_const_mul, v1]; field_simp; norm_num
  · rw [f2, integral_add hab hc, integral_sub ha hb, integral_const_mul, integral_const_mul,
      integral_const_mul, v0, v1, v2]
    norm_num
    field_simp
    ring

end OMA.X212C

theorem OMA.solution : type_of% @OMA.S_mo_157686.main := OMA.X212C.sol
