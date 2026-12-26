import OMAStatements.S_mo_479608
import Mathlib

open OMA.S_mo_479608 MeasureTheory Real
open scoped ContDiff

namespace OMA_H_S

lemma semin_nonneg (u : Wave) : 0 ≤ semin u := by
  unfold semin
  refine intervalIntegral.integral_nonneg (by positivity) fun t _ => ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun r _ => ?_
  unfold kernel; positivity

lemma ltwo_nonneg (u : Wave) : 0 ≤ ltwo u :=
  intervalIntegral.integral_nonneg (by positivity) fun t _ => sq_nonneg _

lemma icos (k : ℤ) (hk : k ≠ 0) : ∫ t in (0:ℝ)..2*π, cos (k*t) = 0 := by
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) h, integral_cos]
  have : sin ((k:ℝ)*(2*π)) = 0 := by
    have := sin_int_mul_pi (2*k)
    push_cast at this
    rw [← this]; ring_nf
  simp [this]

lemma isin (k : ℤ) : ∫ t in (0:ℝ)..2*π, sin (k*t) = 0 := by
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) h, integral_sin]
  have : cos ((k:ℝ)*(2*π)) = 1 := cos_int_mul_two_pi k
  simp [this]

lemma cc (n : ℕ) : ∫ t in (0:ℝ)..2*π, cos t * cos (((n+1 : ℕ):ℝ)*t) = if n = 0 then π else 0 := by
  have e : ∀ t : ℝ, cos t * cos (((n+1 : ℕ):ℝ)*t) = (cos (((n:ℤ):ℝ)*t) + cos ((((n:ℤ)+2 : ℤ):ℝ)*t))/2 := by
    intro t
    have h1 : (((n:ℤ)):ℝ)*t = ((n+1 : ℕ):ℝ)*t - t := by push_cast; ring
    have h2 : (((n:ℤ)+2 : ℤ):ℝ)*t = ((n+1 : ℕ):ℝ)*t + t := by push_cast; ring
    rw [h1, h2, cos_sub, cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    icos ((n:ℤ)+2) (by omega)]
  split_ifs with h
  · subst h; simp
  · rw [icos (n:ℤ) (by omega)]; simp

lemma cs (n : ℕ) : ∫ t in (0:ℝ)..2*π, cos t * sin (((n+1 : ℕ):ℝ)*t) = 0 := by
  have e : ∀ t : ℝ, cos t * sin (((n+1 : ℕ):ℝ)*t) = (sin (((n:ℤ):ℝ)*t) + sin ((((n:ℤ)+2 : ℤ):ℝ)*t))/2 := by
    intro t
    have h1 : (((n:ℤ)):ℝ)*t = ((n+1 : ℕ):ℝ)*t - t := by push_cast; ring
    have h2 : (((n:ℤ)+2 : ℤ):ℝ)*t = ((n+1 : ℕ):ℝ)*t + t := by push_cast; ring
    rw [h1, h2, sin_sub, sin_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    isin, isin]
  simp

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_479608.main := by
  have pp := pi_pos
  constructor
  · rintro ⟨N, hN⟩
    have h1 := hN (fun p => p.1^2 + p.2^2 - 1) (by fun_prop)
    have h0 := hN (fun _ => 0) contDiff_const
    have r : restriction (fun p => p.1^2 + p.2^2 - 1) = restriction (fun _ => 0) := by
      funext t; simp [restriction, cos_sq_add_sin_sq]
    rw [r, h0] at h1
    have r0 : restriction (fun _ => 0) = fun _ => 0 := rfl
    have d1 : dx (fun _ => 0) = fun _ => 0 := by funext t; simp [dx]
    have d2 : dy (fun _ => 0) = fun _ => 0 := by funext t; simp [dy]
    have z : ambient (fun _ => 0) = 0 := by
      simp [ambient, r0, d1, d2, oneSq, half, ltwo, semin, kernel]
    have e1 : dx (fun p => p.1^2 + p.2^2 - 1) = fun t => 2 * cos t := by
      funext t; simp [dx]
    have e2 : dy (fun p => p.1^2 + p.2^2 - 1) = fun t => 2 * sin t := by
      funext t; simp [dy]
    rw [z] at h1
    unfold ambient at h1
    rw [e1, e2] at h1
    have a : ltwo (fun t => 2 * cos t) = 4 * π := by
      unfold ltwo
      simp only [mul_pow]
      rw [intervalIntegral.integral_const_mul, integral_cos_sq]
      simp; ring
    unfold half oneSq at h1
    have := OMA_H_S.semin_nonneg (fun t => 2 * cos t)
    have := OMA_H_S.semin_nonneg (fun t => 2 * sin t)
    have := OMA_H_S.ltwo_nonneg (fun t => 2 * sin t)
    have := OMA_H_S.ltwo_nonneg (restriction (fun p => p.1^2 + p.2^2 - 1))
    have := OMA_H_S.ltwo_nonneg (deriv (restriction (fun p => p.1^2 + p.2^2 - 1)))
    linarith
  · have m : ∀ n : ℕ, modeSq cos (n+1) = if n = 0 then π * (Real.sqrt 2)^3 else 0 := by
      intro n
      unfold modeSq
      simp only [OMA_H_S.cc, OMA_H_S.cs]
      split_ifs with h
      · subst h
        rw [div_self pp.ne']
        norm_num
      · simp
    have hs : HasSum (fun n : ℕ => modeSq cos (n+1)) (π * (Real.sqrt 2)^3) := by
      simp only [m]
      exact hasSum_ite_eq 0 _
    refine ⟨cos, cos_periodic, contDiff_cos, hs.summable, ?_⟩
    unfold spectral
    rw [hs.tsum_eq, integral_cos]
    have d : deriv cos = fun t => -sin t := Real.deriv_cos'
    have a : ltwo cos = π := by
      unfold ltwo; rw [integral_cos_sq]; simp
    have b : ltwo (fun t => -sin t) = π := by
      unfold ltwo; simp only [neg_sq]; rw [integral_sin_sq]; simp
    unfold oneSq half
    rw [d, a, b]
    have := OMA_H_S.semin_nonneg (fun t => -sin t)
    have s2 : Real.sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have s3 : Real.sqrt 2 < 3/2 := by
      nlinarith [Real.sqrt_nonneg 2]
    have e : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, s2]
    rw [e]
    simp only [sin_two_pi, sin_zero, sub_self]
    norm_num
    nlinarith
