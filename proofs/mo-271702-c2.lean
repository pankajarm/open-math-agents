import OMAStatements.S_mo_271702_c2
import Mathlib

namespace W6_271702

open Real intervalIntegral

lemma d_exp_neg (x : ℝ) : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
  have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  simpa [Function.comp_def] using h

lemma telescope (N : ℕ) :
    ∑ i ∈ Finset.range N, OMA.S_mo_271702_c2.gap i = Nat.nth Nat.Prime N - 2 := by
  have hm : Monotone (Nat.nth Nat.Prime) := Nat.nth_monotone Nat.infinite_setOfPred_prime
  unfold OMA.S_mo_271702_c2.gap
  rw [Finset.sum_range_tsub hm, Nat.nth_prime_zero_eq_two]

lemma int_exp : ∫ t in (0 : ℝ)..1, Real.exp (-t) = 1 - Real.exp (-1) := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    have := (d_exp_neg x).neg
    rw [neg_neg] at this
    exact this
  rw [integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

lemma int_texp : ∫ t in (0 : ℝ)..1, t * Real.exp (-t) = 1 - 2 * Real.exp (-1) := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => -(t + 1) * Real.exp (-t)) (x * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) x := by
      exact ((hasDerivAt_id' x).add_const 1).neg
    have h2 := d_exp_neg x
    have := h1.mul h2
    exact this.congr_deriv (by ring)
  rw [integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

lemma ratio : (1 - 2 * Real.exp (-1)) / (1 - Real.exp (-1)) = (Real.exp 1 - 2) / (Real.exp 1 - 1) := by
  have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h1 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 1 - 1 ≠ 0 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have h3 : 1 - Real.exp (-1) ≠ 0 := by
    intro h
    have : Real.exp (-1) = 1 := by linarith
    rw [this, one_mul] at he
    apply h2; linarith
  rw [div_eq_div_iff h3 h2]
  linear_combination (-1 : ℝ) * he

end W6_271702

theorem OMA.solution : type_of% @OMA.S_mo_271702_c2.main := by
  refine ⟨W6_271702.telescope, ?_, ?_, ?_⟩
  · rw [W6_271702.int_texp, W6_271702.int_exp, W6_271702.ratio]
  · have h := Real.exp_one_gt_two
    apply div_pos <;> linarith
  · have h2 := Real.exp_one_gt_two
    have h3 := Real.exp_one_lt_three
    rw [div_lt_iff₀ (by linarith)]
    linarith
