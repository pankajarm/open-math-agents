import OMAStatements.S_mo_418430
import Mathlib
-- Credit: @pankajarm

open ComplexConjugate

theorem OMA.x212w4_gA (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ))) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]
      congr 1
      push_cast
      ring
    rw [this]
    simp

theorem OMA.x212w4_gP (N : ℕ) (c : ℕ → ℂ) (r θ : ℝ) :
    ((‖OMA.S_mo_418430.polyEval N c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        c n * conj (c m) * (r : ℂ) ^ (n + m) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
  set z := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) with hz
  have h1 : ((‖OMA.S_mo_418430.polyEval N c z‖ ^ 2 : ℝ) : ℂ) =
      OMA.S_mo_418430.polyEval N c z * conj (OMA.S_mo_418430.polyEval N c z) := by
    rw [RCLike.mul_conj]
    push_cast
    rfl
  rw [h1]
  unfold OMA.S_mo_418430.polyEval
  rw [map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  have hzc : conj z = (r : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [hz, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring_nf
  rw [map_mul, map_pow, hzc, hz, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have : Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
      Complex.exp ((n : ℂ) * (Complex.I * (θ : ℂ))) *
        Complex.exp ((m : ℂ) * -(Complex.I * (θ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [this, pow_add]
  ring

theorem OMA.x212w4_g1 (N : ℕ) (c : ℕ → ℂ) (r : ℝ) :
    (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖OMA.S_mo_418430.polyEval N c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) =
      ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) := by
  apply Complex.ofReal_injective
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [OMA.x212w4_gP N c r]
  have hint : ∀ n m : ℕ, IntervalIntegrable (fun θ : ℝ => c n * conj (c m) * (r : ℂ) ^ (n + m) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)))
          MeasureTheory.volume 0 (2 * Real.pi) := fun n m => by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun n _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  simp_rw [intervalIntegral.integral_finsetSum (fun m _ => hint _ m)]
  simp_rw [intervalIntegral.integral_const_mul, OMA.x212w4_gA]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_eq_single n]
  · simp only [sub_self, if_true]
    rw [RCLike.mul_conj]
    push_cast
    field_simp
    rw [two_mul]
    rfl
  · intro m _ hm
    rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd hn h

theorem OMA.solution : type_of% @OMA.S_mo_418430.main := by
  intro N c
  refine ⟨OMA.x212w4_g1 N c, ?_, ?_⟩
  · intro r₁ r₂ h1 h2
    rw [OMA.x212w4_g1, OMA.x212w4_g1]
    apply Finset.sum_le_sum
    intro n _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 _) (by positivity)
  · intro r h0 h1
    rw [OMA.x212w4_g1]
    apply Finset.sum_le_sum
    intro n _
    have : r ^ (2 * n) ≤ 1 := pow_le_one₀ h0 h1
    nlinarith [sq_nonneg ‖c n‖]
