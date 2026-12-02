import OMAStatements.S_mo_480673
import Mathlib

lemma OMA.aux480673_cos (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * k * x) = 0 := by
  have hc : (2 * Real.pi * k : ℝ) ≠ 0 := by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have := Real.pi_pos
    positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
  have : Real.sin (2 * Real.pi * k * 1) = 0 := by
    have := Real.sin_int_mul_pi (2 * k)
    rw [← this]; congr 1; push_cast; ring
  rw [mul_one] at this
  simp [this]

lemma OMA.aux480673_sq (N : ℕ) (x : ℝ) :
    ‖∑ n ∈ Finset.range (N + 1),
        Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2 =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        Real.cos (2 * Real.pi * (((2 : ℤ) ^ n - 2 ^ m : ℤ) : ℝ) * x) := by
  set S := ∑ n ∈ Finset.range (N + 1),
        Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))
  have h1 : (‖S‖ ^ 2 : ℝ) = (S * (starRingEnd ℂ) S).re := by
    rw [Complex.mul_conj, Complex.sq_norm]; simp
  rw [h1, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : 2 * (Real.pi : ℂ) * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ) +
      (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (((2 : ℝ) ^ m * x : ℝ) : ℂ)) =
      ((2 * Real.pi * (((2 : ℤ) ^ n - 2 ^ m : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  simp_rw [OMA.aux480673_sq]
  have hc : ∀ n m : ℕ, Continuous
      (fun x : ℝ => Real.cos (2 * Real.pi * (((2 : ℤ) ^ n - 2 ^ m : ℤ) : ℝ) * x)) := fun n m =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hint : ∀ n m : ℕ, IntervalIntegrable
      (fun x : ℝ => Real.cos (2 * Real.pi * (((2 : ℤ) ^ n - 2 ^ m : ℤ) : ℝ) * x))
      MeasureTheory.volume 0 1 := fun n m => (hc n m).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (continuous_finsetSum _ (fun m _ => hc n m)).intervalIntegrable _ _)]
  have key : ∀ n ∈ Finset.range (N + 1),
      ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range (N + 1),
        Real.cos (2 * Real.pi * (((2 : ℤ) ^ n - 2 ^ m : ℤ) : ℝ) * x) = 1 := by
    intro n hn
    rw [intervalIntegral.integral_finsetSum (fun m _ => hint n m)]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      apply OMA.aux480673_cos
      intro h
      apply hmn
      have : (2 : ℤ) ^ n = 2 ^ m := by linarith
      exact (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)).symm
    · intro h; exact absurd hn h
  rw [Finset.sum_congr rfl key]
  simp
