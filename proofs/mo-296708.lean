import OMAStatements.S_mo_296708
import Mathlib

namespace OMA.W268

open OMA.S_mo_296708 ArithmeticFunction

theorem expDiff (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem lip (X : ℕ) (s t : ℝ) : ‖expSum X s - expSum X t‖ ≤ slopeBound X * |s - t| := by
  unfold expSum slopeBound
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := expDiff (2 * Real.pi * n * s) (2 * Real.pi * n * t)
  have h2 : |2 * Real.pi * n * s - 2 * Real.pi * n * t| = 2 * Real.pi * n * |s - t| := by
    rw [show 2 * Real.pi * n * s - 2 * Real.pi * n * t = (2 * Real.pi * n) * (s - t) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
  rw [h2] at h
  calc |vonMangoldt n| * _ ≤ |vonMangoldt n| * (2 * Real.pi * n * |s - t|) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

theorem dftPart (X N : ℕ) [NeZero N] (j : ℕ) :
    ZMod.dft (coefficients X N) (-(j : ZMod N)) = expSum X ((j : ℝ) / N) := by
  rw [ZMod.dft_apply]
  simp only [coefficients, Finset.smul_sum]
  rw [Finset.sum_comm]
  unfold expSum
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [mul_neg, neg_neg, ZMod.stdAddChar_apply, ← Nat.cast_mul, ZMod.toCircle_natCast,
    smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp

theorem quad (X N : ℕ) [NeZero N] :
    |(∫ t in (0 : ℝ)..1, ‖expSum X t‖) -
       (∑ j ∈ Finset.range N, ‖expSum X ((j : ℝ) / N)‖) / N| ≤ slopeBound X / N := by
  set L := slopeBound X
  set g : ℝ → ℝ := fun t => ‖expSum X t‖ with hg
  have hN : (0 : ℝ) < N := by
    have := NeZero.ne N
    positivity
  have hcont : Continuous g := by
    have : Continuous (expSum X) := by
      unfold expSum
      fun_prop
    exact this.norm
  have hglip : ∀ s t, |g s - g t| ≤ L * |s - t| := fun s t =>
    (abs_norm_sub_norm_le _ _).trans (lip X s t)
  set a : ℕ → ℝ := fun k => (k : ℝ) / N with ha
  have hint : ∀ k < N, IntervalIntegrable g MeasureTheory.volume (a k) (a (k + 1)) :=
    fun k _ => hcont.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [ha]
  have haN : a N = 1 := by simp [ha, hN.ne']
  rw [ha0, haN] at hsum
  have hpiece : ∀ k ∈ Finset.range N,
      |(∫ x in a k..a (k + 1), g x) - g (a k) / N| ≤ L / N * (1 / N) := by
    intro k _
    have hlen : a (k + 1) - a k = 1 / N := by
      simp only [ha]; push_cast; field_simp; ring
    have hle : a k ≤ a (k + 1) := by linarith [show (0:ℝ) < 1 / N by positivity]
    have hc : (∫ x in a k..a (k + 1), g x) - g (a k) / N =
        ∫ x in a k..a (k + 1), (g x - g (a k)) := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hlen, smul_eq_mul]
      ring
    rw [hc, ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (C := L / N) (f := fun x => g x - g (a k)) (by
        intro x hx
        rw [Set.uIoc_of_le hle] at hx
        rw [Real.norm_eq_abs]
        refine (hglip x (a k)).trans ?_
        rw [div_eq_mul_one_div L, ← hlen]
        apply mul_le_mul_of_nonneg_left _ (by
          unfold L slopeBound
          exact Finset.sum_nonneg fun n _ => by positivity)
        rw [abs_of_nonneg (by linarith [hx.1])]
        linarith [hx.2])
    rw [abs_of_nonneg (by linarith), hlen] at this
    exact this
  rw [← hsum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hpiece).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

end OMA.W268

theorem OMA.solution : type_of% @OMA.S_mo_296708.main :=
  fun X N _ => ⟨OMA.W268.dftPart X N, OMA.W268.quad X N⟩
