import OMAStatements.S_mo_202174_c2
import Mathlib

namespace W202174
open OMA.S_mo_202174_c2 Real MeasureTheory

private lemma swap (u : ℝ → ℝ) (hu : Continuous u) (a b : ℝ) :
    HasSum (fun n : ℕ => ∫ t in a..b, u t ^ n / (n.factorial : ℝ)) (∫ t in a..b, exp (u t)) := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hu.continuousOn
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => C ^ n / (n.factorial : ℝ))
    (fun n => by fun_prop) (fun n => .of_forall fun t ht => ?_)
    (.of_forall fun t _ => Real.summable_pow_div_factorial C) (by simp) (.of_forall fun t _ => ?_)
  · rw [norm_div, norm_pow, Real.norm_natCast]
    gcongr
    exact hC t (Set.uIoc_subset_uIcc ht)
  · have := NormedSpace.expSeries_div_hasSum_exp (u t)
    rwa [← Real.exp_eq_exp_ℝ] at this

private lemma wallis (n : ℕ) :
    ∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / (2 * i + 2) =
      (ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (ascPochhammer ℝ n).eval 1 ≠ 0 := (ascPochhammer_pos n 1 one_pos).ne'
    rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have h2 : (1 : ℝ) + n ≠ 0 := by positivity
    have h3 : (2 : ℝ) * n + 2 ≠ 0 := by positivity
    field_simp
    ring

private lemma half (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval (3 / 2) = 1 / (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (ascPochhammer ℝ n).eval (3 / 2) ≠ 0 := (ascPochhammer_pos n _ (by norm_num)).ne'
    have h4 : (2 : ℝ) * n + 1 ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h4] at ih
    have h2 : (3 / 2 : ℝ) + n ≠ 0 := by positivity
    have h3 : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, div_eq_div_iff (mul_ne_zero h1 h2) h3]
    push_cast
    linear_combination (n + 3 / 2 : ℝ) * ih

private lemma bessel (z : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), exp (z * cos θ) = 2 * exp (-z) * ∫ φ in (0 : ℝ)..π, exp (2 * z * sin φ ^ 2) := by
  have h1 : ∫ θ in (0 : ℝ)..(2 * π), exp (z * cos θ) = ∫ θ in (0 : ℝ)..(2 * π), exp (z * cos (θ + π)) := by
    rw [intervalIntegral.integral_comp_add_right (fun θ => exp (z * cos θ))]
    have hp : Function.Periodic (fun θ => exp (z * cos θ)) (2 * π) := fun θ => by simp
    have := hp.intervalIntegral_add_eq 0 π
    rw [zero_add] at this
    rw [this, zero_add, add_comm]
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := π) (fun θ => exp (z * cos (θ + π)))
    (two_ne_zero (α := ℝ))
  rw [mul_zero, smul_eq_mul] at h2
  have h3 : ∀ φ : ℝ, exp (z * cos (2 * φ + π)) = exp (-z) * exp (2 * z * sin φ ^ 2) := fun φ => by
    rw [← exp_add, cos_add_pi, cos_two_mul, cos_sq']
    congr 1; ring
  simp only [h3] at h2
  rw [intervalIntegral.integral_const_mul] at h2
  rw [h1]
  linarith

private lemma sI (z : ℝ) : HasSum (term 1 (2 * z)) (exp z * I₀ z) := by
  have h := (swap (fun φ => 2 * z * sin φ ^ 2) (by fun_prop) 0 π).mul_left (1 / π)
  have h2 : exp z * I₀ z = 1 / π * ∫ φ in (0 : ℝ)..π, exp (2 * z * sin φ ^ 2) := by
    rw [I₀, bessel, exp_neg]
    have := exp_ne_zero z
    field_simp
  rw [h2]
  refine h.congr_fun fun n => ?_
  have h3 : ∀ φ : ℝ, (2 * z * sin φ ^ 2) ^ n / (n.factorial : ℝ) = (2 * z) ^ n / n.factorial * sin φ ^ (2 * n) :=
    fun φ => by rw [mul_pow, ← pow_mul]; ring
  simp only [h3]
  rw [intervalIntegral.integral_const_mul, integral_sin_pow_even, wallis, term]
  have := pi_ne_zero
  have h1 : (ascPochhammer ℝ n).eval 1 ≠ 0 := (ascPochhammer_pos n 1 one_pos).ne'
  field_simp

private lemma sE (z : ℝ) : HasSum (fun n => z * term (3 / 2) (-z ^ 2) n) (∫ t in (0 : ℝ)..z, exp (-t ^ 2)) := by
  refine (swap (fun t => -t ^ 2) (by fun_prop) 0 z).congr_fun fun n => ?_
  have h3 : ∀ t : ℝ, (-t ^ 2) ^ n / (n.factorial : ℝ) = (-1) ^ n / n.factorial * t ^ (2 * n) :=
    fun t => by rw [neg_pow, ← pow_mul]; ring
  simp only [h3]
  rw [intervalIntegral.integral_const_mul, integral_pow, term, neg_pow, ← pow_mul]
  have h1 : (ascPochhammer ℝ n).eval (3 / 2) ≠ 0 := (ascPochhammer_pos n _ (by norm_num)).ne'
  have h2 := half n
  have h4 : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h4] at h2
  have h5 : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [zero_pow (by omega), sub_zero]
  field_simp
  rw [pow_succ]
  linear_combination (z ^ (2 * n) * z) * h2

end W202174

open OMA.S_mo_202174_c2 W202174 Real in
theorem OMA.solution : type_of% @OMA.S_mo_202174_c2.main := by
  intro z
  have h1 : I₀ z = exp (-z) * M 1 (2 * z) := by
    rw [M, (sI z).tsum_eq, ← mul_assoc, ← exp_add]; simp
  have h2 : (1 / π) * (∫ θ in (0 : ℝ)..(2 * π), exp (z * cos θ)) = 2 * I₀ z := by
    rw [I₀]; have := pi_ne_zero; field_simp
  have h3 : 0 < I₀ z := by
    refine mul_pos (by positivity) (intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun _ => exp_pos _) (by positivity))
  refine ⟨⟨(sI z).summable, h1⟩, ⟨?_, ?_⟩, h2, ?_⟩
  · by_cases hz : z = 0
    · subst hz
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      have : n ≠ 0 := by simpa using hn
      simp [term, this]
    · exact (summable_mul_left_iff hz).1 (sE z).summable
  · rw [erf, ← (sE z).tsum_eq, tsum_mul_left, M, mul_assoc]
  · rw [h2, ← h1]; linarith
