import OMAStatements.S_mo_134762_c2
import Mathlib

namespace P1_mo_134762

open OMA.S_mo_134762_c2 Polynomial

theorem e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_frac (n k : ℕ) :
    e (((k : ℝ) + 1) / (n + 1)) = Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)) ^ (k + 1) := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `∏_{k<n} (x - ω^{k+1}) = ∑_{j<n+1} x^j` for a primitive `(n+1)`-st root of unity `ω`. -/
theorem prod_eq_geom (n : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω (n + 1)) (x : ℂ) :
    ∏ k ∈ Finset.range n, (x - ω ^ (k + 1)) = ∑ j ∈ Finset.range (n + 1), x ^ j := by
  have h1 := X_pow_sub_C_eq_prod hω (Nat.succ_pos n) (one_pow (n + 1) : (1 : ℂ) ^ (n + 1) = 1)
  rw [Finset.prod_range_succ'] at h1
  have h2 : (∑ j ∈ Finset.range (n + 1), (X : ℂ[X]) ^ j) * (X - 1) = X ^ (n + 1) - 1 := geom_sum_mul _ _
  have h3 : (∏ k ∈ Finset.range n, (X - C (ω ^ (k + 1) * 1))) * (X - C 1) =
      (∑ j ∈ Finset.range (n + 1), (X : ℂ[X]) ^ j) * (X - C 1) := by
    rw [map_one, h2]
    simpa using h1.symm
  have h4 := mul_right_cancel₀ (X_sub_C_ne_zero (1 : ℂ)) h3
  have h5 := congrArg (Polynomial.eval x) h4
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using h5

theorem formula (n : ℕ) (t0 t : ℝ) :
    f n t0 t = (∑ j ∈ Finset.range (n + 1), e (t - t0) ^ j) / ((n : ℂ) + 1) := by
  set ω := Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)) with hωdef
  have hω : IsPrimitiveRoot ω (n + 1) := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  have hw : e t0 ≠ 0 := Complex.exp_ne_zero _
  have ht : e t = e t0 * e (t - t0) := by rw [← e_add]; congr 1; ring
  have hpw : e t0 ^ n = ∏ _k ∈ Finset.range n, e t0 := by simp
  unfold f
  rw [Finset.prod_div_distrib]
  have hnum : ∏ k ∈ Finset.range n, (e t - e (t0 + ((k : ℝ) + 1) / (n + 1))) =
      e t0 ^ n * ∑ j ∈ Finset.range (n + 1), e (t - t0) ^ j := by
    rw [← prod_eq_geom n ω hω, hpw, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [e_add, e_frac, ht]
    ring
  have hden : ∏ k ∈ Finset.range n, (e t0 - e (t0 + ((k : ℝ) + 1) / (n + 1))) =
      e t0 ^ n * ((n : ℂ) + 1) := by
    have hg : ∑ j ∈ Finset.range (n + 1), (1 : ℂ) ^ j = (n : ℂ) + 1 := by simp
    rw [← hg, ← prod_eq_geom n ω hω, hpw, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [e_add, e_frac]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ hw)]

theorem norm_e (s : ℝ) : ‖e s‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_ne_one (s : ℝ) (hs : ∀ m : ℤ, s ≠ m) : e s ≠ 1 := by
  intro h
  unfold e at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  apply hs m
  have hm' := congrArg Complex.im hm
  simp at hm'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have : 2 * Real.pi * s = 2 * Real.pi * m := by linarith
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  exact mul_left_cancel₀ h2 this

theorem norm_one_add_lt (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) : ‖z + 1‖ < 2 := by
  have hs : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz]; norm_num
  have hre : z.re < 1 := by
    rcases lt_or_eq_of_le (show z.re ≤ 1 by nlinarith [mul_self_nonneg z.im]) with h | h
    · exact h
    · exfalso
      apply h1
      have him : z.im = 0 := by nlinarith [mul_self_nonneg z.im]
      exact Complex.ext (by simpa using h) (by simpa using him)
  have hsq : ‖z + 1‖ ^ 2 = 2 + 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    nlinarith
  nlinarith [norm_nonneg (z + 1)]

theorem geom_lt (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    ‖∑ j ∈ Finset.range (m + 2), z ^ j‖ < (m : ℝ) + 2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hb : ‖∑ j ∈ Finset.range m, z ^ (j + 1 + 1)‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz]
  have hc := norm_one_add_lt z hz h1
  calc ‖∑ j ∈ Finset.range m, z ^ (j + 1 + 1) + z ^ (0 + 1) + z ^ 0‖
      ≤ ‖∑ j ∈ Finset.range m, z ^ (j + 1 + 1)‖ + ‖z ^ (0 + 1) + z ^ 0‖ := by
        rw [add_assoc]; exact norm_add_le _ _
    _ < (m : ℝ) + 2 := by
        have : z ^ (0 + 1) + z ^ 0 = z + 1 := by simp
        rw [this]; linarith

end P1_mo_134762

theorem OMA.solution : type_of% @OMA.S_mo_134762_c2.main := by
  intro n t0 t
  refine ⟨P1_mo_134762.formula n t0 t, ?_, ?_⟩
  · rw [P1_mo_134762.formula]
    have h0 : OMA.S_mo_134762_c2.e (t0 - t0) = 1 := by
      simp [OMA.S_mo_134762_c2.e]
    rw [h0]
    have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    exact div_self hne
  · intro hn hs
    rw [P1_mo_134762.formula]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [norm_div]
    have hden : ‖((m + 1 : ℕ) : ℂ) + 1‖ = (m : ℝ) + 2 := by
      rw [show ((m + 1 : ℕ) : ℂ) + 1 = (((m : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hden, div_lt_one (by positivity)]
    exact P1_mo_134762.geom_lt m _ (P1_mo_134762.norm_e _) (P1_mo_134762.e_ne_one _ hs)
