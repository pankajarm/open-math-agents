import OMAStatements.S_mo_264623
import Mathlib

namespace OMA_H_S

open OMA.S_mo_264623

lemma part0 (r : ℝ) (hr : 0 < r) (u : ℂ) (hu : u ≠ 0) :
    IsConnected (localFiber 0 u r) := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have key : localFiber 0 u r = Metric.ball 0 (min r (‖u‖ * Real.sqrt r)) := by
    ext z
    simp only [localFiber, Set.mem_setOf_eq, sub_zero, Metric.mem_ball, dist_zero_right,
      lt_min_iff, norm_pow, norm_div]
    refine and_congr_right (fun _ => ?_)
    rw [← Real.lt_sqrt (by positivity), div_lt_iff₀ hu', mul_comm]
  rw [key]
  have hp : 0 < min r (‖u‖ * Real.sqrt r) :=
    lt_min hr (mul_pos hu' (Real.sqrt_pos.mpr hr))
  exact (convex_ball (0:ℂ) _).isConnected ⟨0, Metric.mem_ball_self hp⟩

lemma part1 (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (u : ℂ) (hu : u ≠ 0) (hur : ‖u‖ < r) :
    ¬ IsPreconnected (localFiber 1 u r) := by
  intro h
  have hmem : ∀ w : ℂ, w^2 = 1 → w * u ∈ localFiber 1 u r := by
    intro w hw
    have hn : ‖w‖ = 1 := by
      have h2 : ‖w‖^2 = 1 := by rw [← norm_pow, hw, norm_one]
      nlinarith [norm_nonneg w]
    refine ⟨?_, ?_⟩
    · rw [norm_mul, hn, one_mul]; exact hur
    · rw [mul_div_cancel_right₀ _ hu, hw, sub_self, norm_zero]; exact hr
  have h1 := hmem 1 (by norm_num)
  have h2 := hmem (-1) (by norm_num)
  have hc : ContinuousOn (fun z : ℂ => (z/u).re) (localFiber 1 u r) :=
    (Complex.continuous_re.comp (continuous_id.div_const u)).continuousOn
  have := h.intermediate_value h2 h1 hc
  have h0 : (0:ℝ) ∈ Set.Icc ((-1 * u / u).re) ((1 * u / u).re) := by
    rw [mul_div_cancel_right₀ _ hu, mul_div_cancel_right₀ _ hu]
    norm_num
  obtain ⟨z, hz, hz0⟩ := this h0
  have hz2 := hz.2
  simp only at hz0
  have e : (z/u)^2 - 1 = ((-((z/u).im^2) - 1 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, hz0]
    · simp [pow_two, Complex.mul_im, hz0]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at hz2
  rw [abs_of_nonpos (by nlinarith [sq_nonneg (z/u).im])] at hz2
  nlinarith [sq_nonneg (z/u).im]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_264623.main := by
  intro r hr hr1 u hu hur
  exact ⟨OMA_H_S.part0 r hr u hu, OMA_H_S.part1 r hr hr1 u hu hur⟩
