import OMAStatements.S_mo_148548
import Mathlib

namespace OMA.W228

theorem bound_lt (a : ℕ → ℂ) (h1 : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius)
    (t : NNReal) (ht : t < 1) : ∃ C > 0, ∀ n, ‖a n‖ * (t : ℝ) ^ n ≤ C := by
  obtain ⟨C, hC, h⟩ := (FormalMultilinearSeries.ofScalars ℂ a).norm_mul_pow_le_of_lt_radius
    (r := t) (lt_of_lt_of_le (by exact_mod_cast ht) h1)
  refine ⟨C, hC, fun n => ?_⟩
  have := h n
  rwa [FormalMultilinearSeries.ofScalars_norm] at this

theorem radius_ge (d : ℕ) (scale : ℝ) (a : ℕ → ℂ) (hs : 0 < scale)
    (h1 : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_148548.lagged d scale a)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have hr' : r < 1 := by exact_mod_cast hr
  set t : NNReal := (r + 1) / 2 with ht
  have hrt : r < t := by
    rw [ht, NNReal.coe_lt_coe.symm]; push_cast
    have : (r : ℝ) < 1 := by exact_mod_cast hr'
    linarith
  have ht1 : t < 1 := by
    rw [ht, NNReal.coe_lt_coe.symm]; push_cast
    have : (r : ℝ) < 1 := by exact_mod_cast hr'
    linarith
  have htpos : (0 : ℝ) < t := lt_of_le_of_lt (NNReal.coe_nonneg r) (by exact_mod_cast hrt)
  set u : NNReal := r / t with hu
  have hu1 : u < 1 := by
    rw [hu, NNReal.coe_lt_coe.symm]; push_cast
    rw [div_lt_one htpos]; exact_mod_cast hrt
  have hrtu : (r : ℝ) = t * u := by
    rw [hu]; push_cast; field_simp
  obtain ⟨C1, hC1, h1'⟩ := bound_lt a h1 t ht1
  obtain ⟨C2, hC2, h2'⟩ := bound_lt a h1 u hu1
  refine FormalMultilinearSeries.le_radius_of_bound _ (scale ^ d * C1 * C2) fun k => ?_
  rw [FormalMultilinearSeries.ofScalars_norm]
  unfold OMA.S_mo_148548.lagged
  have hsd : 0 < scale ^ d := pow_pos hs d
  split_ifs with hk
  · rw [norm_mul, norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    have hu0 : (0 : ℝ) ≤ u := NNReal.coe_nonneg u
    have hu1' : (u : ℝ) ≤ 1 := by exact_mod_cast hu1.le
    have e1 : (r : ℝ) ^ k = (t : ℝ) ^ k * ((u : ℝ) ^ (k - d) * (u : ℝ) ^ d) := by
      rw [← pow_add, Nat.sub_add_cancel hk.le, hrtu, mul_pow]
    rw [e1]
    have hud : (u : ℝ) ^ d ≤ 1 := pow_le_one₀ hu0 hu1'
    have A := h1' k
    have B := h2' (k - d)
    have n1 : 0 ≤ ‖a k‖ * (t : ℝ) ^ k := by positivity
    have n2 : 0 ≤ ‖a (k - d)‖ * (u : ℝ) ^ (k - d) := by positivity
    calc scale ^ d * ‖a k‖ * ‖a (k - d)‖ * ((t : ℝ) ^ k * ((u : ℝ) ^ (k - d) * (u : ℝ) ^ d))
        = scale ^ d * (‖a k‖ * (t : ℝ) ^ k) * (‖a (k - d)‖ * (u : ℝ) ^ (k - d)) * (u : ℝ) ^ d := by
          ring
      _ ≤ scale ^ d * (‖a k‖ * (t : ℝ) ^ k) * (‖a (k - d)‖ * (u : ℝ) ^ (k - d)) * 1 := by
          gcongr
      _ ≤ scale ^ d * C1 * C2 := by
          rw [mul_one]; gcongr
  · simp only [norm_zero, zero_mul]; positivity

end OMA.W228

open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a _ hs _ h1
  have hR := OMA.W228.radius_ge d scale a hs h1
  refine ⟨hR, ?_⟩
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_148548.lagged d scale a)).radius :=
    lt_of_lt_of_le zero_lt_one hR
  have H := (FormalMultilinearSeries.ofScalars ℂ
    (OMA.S_mo_148548.lagged d scale a)).hasFPowerSeriesOnBall hpos
  intro y hy
  exact H.analyticAt_of_mem (Metric.eball_subset_eball hR hy)
