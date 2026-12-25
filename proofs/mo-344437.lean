import OMAStatements.S_mo_344437
import Mathlib

namespace OMA_H_S
open OMA.S_mo_344437 Real Complex

lemma summ (a : ℝ) (ha : 0 < a) : Summable (fun n : ℤ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
  have h := (summable_jacobiTheta₂_term_iff 0 (Complex.I * a)).2 (by simpa using ha)
  have h2 := h.norm
  refine h2.congr (fun n => ?_)
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp
  ring

lemma theta_fe (a : ℝ) (ha : 0 < a) : theta a = 1 / a ^ (1/2 : ℝ) * theta (1/a) := by
  have h := Real.tsum_exp_neg_mul_int_sq ha
  unfold theta
  rw [h]
  congr 1
  refine tsum_congr (fun n => ?_)
  congr 1
  ring

lemma eta_fe (t : ℝ) (ht : 0 < t) :
    ‖ModularForm.eta (Complex.I * (1/t : ℝ))‖ ^ 2 = t * ‖ModularForm.eta (Complex.I * t)‖ ^ 2 := by
  have hz : 0 < (Complex.I * t).im := by simpa using ht
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hz
  simp only [Function.comp, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  have e : -1 / (Complex.I * t) = Complex.I * (1/t : ℝ) := by
    have : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    rw [Complex.I_sq]
  have hs : ∀ w : ℂ, ‖Complex.sqrt w‖ ^ 2 = ‖w‖ := by
    intro w
    rw [← norm_pow]
    congr 1
    first
      | exact Complex.sq_sqrt w
      | exact Complex.sqrt_sq w
      | (unfold Complex.sqrt; exact Complex.cpow_nat_inv_pow w two_ne_zero)
      | simp [Complex.sqrt, sq, ← Complex.cpow_add]
  rw [e] at h
  rw [h, norm_mul, norm_mul, norm_inv, mul_pow, mul_pow, inv_pow, hs, hs]
  simp [abs_of_pos ht]

lemma theta_lim : Filter.Tendsto theta Filter.atTop (nhds 1) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
    (f := fun (a : ℝ) (n : ℤ) => Real.exp (-Real.pi * a * (n : ℝ) ^ 2))
    (g := fun n : ℤ => if n = 0 then (1:ℝ) else 0)
    (bound := fun n : ℤ => Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2)) (summ 1 one_pos) ?_ ?_
  · rw [tsum_ite_eq] at this
    exact this
  · intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp only [if_neg hk]
      refine Real.tendsto_exp_atBot.comp ?_
      have h2 : (0:ℝ) < (k:ℝ)^2 := by
        have : (k:ℝ) ≠ 0 := by exact_mod_cast hk
        positivity
      exact (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 Real.pi_pos) Filter.tendsto_id).atBot_mul_const h2
  · filter_upwards [Filter.eventually_ge_atTop 1] with a ha k
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_mul, neg_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr

lemma prod_lim : Filter.Tendsto (fun q : ℂ => ∏' (n : ℕ), (1 - q ^ (n + 1))) (nhds 0) (nhds 1) := by
  have := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := nhds 0) (g := 0)
    (f := fun (q : ℂ) (n : ℕ) => -q ^ (n + 1)) (bound := fun n => (1 / 2 : ℝ) ^ (n + 1))
  simp only [Pi.zero_apply, norm_neg, norm_pow, add_zero, tprod_one] at this
  simp_rw [sub_eq_add_neg]
  refine this
    (by simpa only [pow_succ'] using (summable_geometric_of_abs_lt_one (by norm_num)).mul_left _)
    (fun k => by simpa using ((continuous_pow (M := ℂ) (k + 1)).tendsto 0).neg) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq k
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le _

lemma eta_norm (t : ℝ) : ‖ModularForm.eta (Complex.I * t)‖ ^ 2 =
    Real.exp (-(2 * Real.pi * t * 1 / 12)) *
      ‖∏' (n : ℕ), (1 - (Real.exp (-2 * Real.pi * t) : ℂ) ^ (n + 1))‖ ^ 2 := by
  unfold ModularForm.eta
  rw [norm_mul, mul_pow]
  congr 1
  · rw [Function.Periodic.norm_qParam, ← Real.exp_nat_mul]
    congr 1
    simp
    ring
  · congr 2
    refine tprod_congr (fun n => ?_)
    rw [ModularForm.eta_q_eq_pow, Complex.ofReal_exp]
    congr 3
    push_cast
    linear_combination (2 * (Real.pi:ℂ) * t) * Complex.I_sq

lemma long (R : ℝ) (hR : 0 < R) :
    Filter.Tendsto (fun t => Z R t * Real.exp (-(2 * Real.pi * t * 1 / 12)))
        Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun t : ℝ => theta (2 * t / R ^ 2)) Filter.atTop (nhds 1) :=
    theta_lim.comp ((Filter.tendsto_id.const_mul_atTop two_pos).atTop_div_const (by positivity))
  have h2 : Filter.Tendsto (fun t : ℝ => theta (t * R ^ 2 / 2)) Filter.atTop (nhds 1) :=
    theta_lim.comp ((Filter.tendsto_id.atTop_mul_const (by positivity : 0 < R^2)).atTop_div_const two_pos)
  have h3 : Filter.Tendsto (fun t : ℝ => (Real.exp (-2 * Real.pi * t) : ℂ)) Filter.atTop (nhds 0) := by
    rw [← Complex.ofReal_zero]
    refine (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp ?_)
    exact Filter.Tendsto.const_mul_atTop_of_neg (by have := Real.pi_pos; linarith) Filter.tendsto_id
  have h4 := ((prod_lim.comp h3).norm.pow 2)
  have h5 := (h1.mul h2).div h4 (by simp)
  simp only [norm_one, one_pow, mul_one, div_one] at h5
  refine h5.congr (fun t => ?_)
  simp only [Z, eta_norm, Function.comp, Pi.div_apply]
  have := (Real.exp_pos (-(2 * Real.pi * t * 1 / 12))).ne'
  field_simp

lemma inv_mod (R t : ℝ) (hR : 0 < R) (ht : 0 < t) : Z R (1 / t) = Z R t := by
  unfold Z
  rw [eta_fe t ht, theta_fe (2 * (1/t) / R ^ 2) (by positivity),
    theta_fe ((1/t) * R ^ 2 / 2) (by positivity)]
  have e1 : 1 / (2 * (1/t) / R ^ 2) = t * R ^ 2 / 2 := by field_simp
  have e2 : 1 / ((1/t) * R ^ 2 / 2) = 2 * t / R ^ 2 := by field_simp
  have e3 : (2 * (1/t) / R ^ 2) ^ (1/2 : ℝ) * ((1/t) * R ^ 2 / 2) ^ (1/2 : ℝ) = 1 / t := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow,
      show 2 * (1/t) / R ^ 2 * ((1/t) * R ^ 2 / 2) = (1/t)^2 by field_simp,
      Real.sqrt_sq (by positivity)]
  rw [e1, e2, mul_mul_mul_comm, one_div_mul_one_div, e3, one_div_one_div]
  rw [mul_comm (theta (t * R ^ 2 / 2)), mul_div_mul_left _ _ ht.ne']

end OMA_H_S

open OMA_H_S OMA.S_mo_344437 in
theorem OMA.solution : type_of% @OMA.S_mo_344437.main := by
  refine ⟨?_, inv_mod, ?_, long, ?_⟩
  · intro R t hR ht
    have hR2 : 0 < R^2 := by positivity
    have s1 := summ (2 * t / R ^ 2) (by positivity)
    have s2 := summ (t * R ^ 2 / 2) (by positivity)
    unfold theta
    rw [tsum_mul_tsum_of_summable_norm s1.norm s2.norm]
    refine tsum_congr (fun p => ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  · intro R t hR
    unfold Z
    rw [mul_comm (theta _)]
    have e1 : t * (2 / R) ^ 2 / 2 = 2 * t / R ^ 2 := by field_simp
    have e2 : 2 * t / (2/R) ^ 2 = t * R ^ 2 / 2 := by field_simp
    rw [e1, e2]
  · intro R hR
    refine ((long R hR).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp]
    rw [inv_eq_one_div, inv_mod R t hR ht]
    congr 3
    field_simp
