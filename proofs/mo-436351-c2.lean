import OMAStatements.S_mo_436351_c2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_436351_c2 Real Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_436351_c2.main := by
  intro q χ S hS hG hlim
  let G := induced q χ S
  let C : ℝ := q.primeFactors.card
  have herr (t : ℝ) : |G t - S t| ≤ C := by
    unfold G induced
    rw [add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi (z : ℂ) : |Complex.arg z / π| ≤ 1 := by
      rw [abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos,one_mul]
      exact Complex.abs_arg_le_pi z
    exact (Finset.sum_le_sum (fun p _ => hi _)).trans (by simp [C])
  have hL : Tendsto (fun T : ℝ => log (log T)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have hu := tendsto_sqrt_atTop.comp hL
  have hdiff : Tendsto (fun T => moment G T - moment S T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((hlim.add (tendsto_const_nhds (x := 2 * C^2))).div_atTop hu)
    filter_upwards [eventually_gt_atTop (0:ℝ),hL.eventually (eventually_gt_atTop 0),
      hu.eventually (eventually_gt_atTop 1)] with T hT hl hh
    let L := log (log T)
    let u := √L
    change 0 < L at hl
    change 1 < u at hh
    have up : 0 < u := by linarith
    have hu2 : u^2 = L := Real.sq_sqrt hl.le
    have point (t : ℝ) : ‖u * ((G t)^2 - (S t)^2)‖ ≤ (S t)^2 + 2 * L * C^2 := by
      rw [Real.norm_eq_abs,abs_le]
      have h := sq_le_sq.mpr ((herr t).trans (le_abs_self _))
      have h1 := mul_le_mul_of_nonneg_left h hl.le
      have h2 := mul_le_mul_of_nonneg_left h up.le
      have h3 : u*C^2 ≤ L*C^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      constructor
      · nlinarith only [h1,mul_nonneg up.le (sq_nonneg (G t-S t)), mul_nonneg hl.le (sq_nonneg C),sq_nonneg (S t + u*(G t-S t)),
          congrArg (fun z => z * (G t-S t)^2) hu2]
      · nlinarith only [h1,h2,h3,sq_nonneg (S t - u*(G t-S t)),
          congrArg (fun z => z * (G t-S t)^2) hu2]
    have hi := intervalIntegral.norm_integral_le_of_norm_le
      (μ := volume) hT.le (ae_of_all _ (fun t _ => point t))
      ((hS T hT).add intervalIntegrable_const)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hG T hT) (hS T hT),
      intervalIntegral.integral_add (hS T hT) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos up] at hi
    change ‖moment (induced q χ S) T - moment S T‖ ≤ (moment S T + 2 * C^2) / u
    unfold moment
    rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos (mul_pos hT hl)]
    simp only [show log (log T) = L from rfl]
    field_simp
    linarith only [hi]
  simpa [G] using hdiff.add hlim
