import OMAStatements.S_oeis_a352905_c2
import Mathlib

open Finset Nat Real Complex

/-! Proof of oeis-a352905-c2. Part (i) is the proof on upstream main of the former edition
(former edition and solution by @ivillar), copied with renamed namespaces as `A352905Aux.partOne`.
Part (ii) is new and uses no copied lemma: n! [x^n] (exp(x) - 1)^m = m! S(n, m) by induction on n
(differentiate), so n! [x^n] exp(exp(x) - 1) = bell n by the coefficient formula for substitution,
and the Cauchy product with sin(x) gives the sum defining `a n`. Part (iii) is (i) rewritten by (ii). -/


/-! Dobinski's formula sum_k k^m / k! = e Bell(m) is proved first (through the expansion of k^m in
falling factorials). Expanding (k - i)^n - (k + i)^n by the binomial theorem gives the sum over m
of ((-i)^m - i^m) binomial(n,m) k^(n-m), so the right side of the conjecture is the sum over m of
w(m) binomial(n,m) Bell(n-m) with w(m) = i ((-i)^m - i^m) / 2. Finally w(2t) = 0 and
w(2t+1) = (-1)^t, which is the formula defining a(n). -/

namespace A352905Aux

open OMA.S_oeis_a352905_c2

theorem mul_desc (k j : ℕ) :
    k * k.descFactorial j = k.descFactorial (j + 1) + j * k.descFactorial j := by
  rw [descFactorial_succ]
  rcases lt_or_ge k j with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    simp
  · have : k = (k - j) + j := by omega
    nth_rw 1 [this]
    ring

theorem pow_expand (m k : ℕ) :
    k ^ m = ∑ j ∈ range (m + 1), stirlingSecond m j * k.descFactorial j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : k ^ (m + 1) = ∑ j ∈ range (m + 1),
        stirlingSecond m j * (k.descFactorial (j + 1) + j * k.descFactorial j) := by
      rw [pow_succ, ih, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [← mul_desc]
      ring
    have h2 : ∑ j ∈ range (m + 1), stirlingSecond m j * (j * k.descFactorial j) =
        ∑ i ∈ range (m + 1),
          (i + 1) * stirlingSecond m (i + 1) * k.descFactorial (i + 1) := by
      rw [sum_range_succ', sum_range_succ (fun i =>
        (i + 1) * stirlingSecond m (i + 1) * k.descFactorial (i + 1)),
        stirlingSecond_eq_zero_of_lt (lt_add_one m)]
      simp only [zero_mul, mul_zero, add_zero]
      apply sum_congr rfl
      intro i _
      ring
    have h3 : ∑ j ∈ range (m + 1),
        stirlingSecond m j * (k.descFactorial (j + 1) + j * k.descFactorial j) =
        ∑ j ∈ range (m + 1), stirlingSecond m j * k.descFactorial (j + 1) +
          ∑ j ∈ range (m + 1), stirlingSecond m j * (j * k.descFactorial j) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    have hz : stirlingSecond (m + 1) 0 = 0 := stirlingSecond_succ_zero m
    rw [sum_range_succ' (fun j => stirlingSecond (m + 1) j * k.descFactorial j), hz,
      zero_mul, add_zero, h1, h3, h2, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [stirlingSecond_succ_succ]
    ring

theorem hasSum_desc (x : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ => (k.descFactorial j : ℝ) * x ^ k / (k.factorial : ℝ))
      (x ^ j * Real.exp x) := by
  have hexp : HasSum (fun i : ℕ => x ^ i / (i.factorial : ℝ)) (Real.exp x) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hterm : ∀ i : ℕ, ((i + j).descFactorial j : ℝ) * x ^ (i + j) / ((i + j).factorial : ℝ) =
      x ^ j * (x ^ i / (i.factorial : ℝ)) := by
    intro i
    have hf : (i.factorial : ℝ) * ((i + j).descFactorial j : ℝ) = ((i + j).factorial : ℝ) := by
      have := Nat.factorial_mul_descFactorial (Nat.le_add_left j i)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hi : (i.factorial : ℝ) ≠ 0 := by positivity
    have hd : ((i + j).descFactorial j : ℝ) ≠ 0 := by
      have : (i + j).descFactorial j ≠ 0 := by
        rw [Ne, descFactorial_eq_zero_iff_lt]
        omega
      exact_mod_cast this
    rw [← hf, pow_add]
    field_simp
  have hshift : HasSum (fun i : ℕ => ((i + j).descFactorial j : ℝ) * x ^ (i + j) /
      ((i + j).factorial : ℝ)) (x ^ j * Real.exp x) := by
    have h := hexp.mul_left (x ^ j)
    simpa only [hterm] using h
  have hzero : ∑ i ∈ range j,
      ((i.descFactorial j : ℝ) * x ^ i / (i.factorial : ℝ)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]
    simp
  have h := (hasSum_nat_add_iff
    (f := fun k : ℕ => (k.descFactorial j : ℝ) * x ^ k / (k.factorial : ℝ)) j).mp hshift
  rw [hzero, add_zero] at h
  exact h

theorem dobinski (x : ℝ) (m : ℕ) :
    HasSum (fun k : ℕ => (k : ℝ) ^ m * x ^ k / (k.factorial : ℝ))
      (∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : ℝ) * (x ^ j * Real.exp x)) := by
  have hj : ∀ j ∈ range (m + 1),
      HasSum (fun k : ℕ => (stirlingSecond m j : ℝ) *
        ((k.descFactorial j : ℝ) * x ^ k / (k.factorial : ℝ)))
        ((Nat.stirlingSecond m j : ℝ) * (x ^ j * Real.exp x)) := by
    intro j _
    exact (hasSum_desc x j).mul_left (stirlingSecond m j : ℝ)
  have h := hasSum_sum hj
  convert h using 1
  ext k
  have hp : (k : ℝ) ^ m = ∑ j ∈ range (m + 1),
      (stirlingSecond m j : ℝ) * (k.descFactorial j : ℝ) := by
    exact_mod_cast pow_expand m k
  rw [hp, sum_mul, sum_div]
  apply sum_congr rfl
  intro j _
  ring


theorem hasSum_bell (m : ℕ) :
    HasSum (fun k : ℕ => ((k : ℂ)) ^ m / (k.factorial : ℂ)) ((bell m : ℂ) * (Real.exp 1 : ℂ)) := by
  have h := dobinski 1 m
  have h' : HasSum (fun k : ℕ => (k : ℝ) ^ m / (k.factorial : ℝ)) ((bell m : ℝ) * Real.exp 1) := by
    have e : (∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : ℝ) * ((1 : ℝ) ^ j * Real.exp 1)) =
        (bell m : ℝ) * Real.exp 1 := by
      unfold bell
      push_cast
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    rw [e] at h
    simpa using h
  have h2 := Complex.hasSum_ofReal.mpr h'
  simpa only [ofReal_div, ofReal_pow, ofReal_natCast,
    ofReal_mul] using h2

/-- The weight w(m) = i ((-i)^m - i^m) / 2. -/
noncomputable def w (m : ℕ) : ℂ := I * ((-I) ^ m - I ^ m) / 2

theorem w_even (t : ℕ) : w (2 * t) = 0 := by
  unfold w
  rw [pow_mul, pow_mul, neg_sq]
  ring

theorem w_odd (t : ℕ) : w (2 * t + 1) = (-1) ^ t := by
  unfold w
  rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq, I_sq]
  have h : I * I = -1 := I_mul_I
  linear_combination (-(-1 : ℂ) ^ t) * h

theorem odd_sum (F : ℕ → ℂ) (hF : ∀ t, F (2 * t) = 0) (N : ℕ) :
    ∑ r ∈ range (2 * N), F r = ∑ t ∈ range N, F (2 * t + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e, sum_range_succ, sum_range_succ, ih, hF N, add_zero,
      sum_range_succ]

theorem expand (n k : ℕ) :
    ((k : ℂ) - I) ^ n - ((k : ℂ) + I) ^ n =
      ∑ m ∈ range (n + 1),
        ((-I) ^ m - I ^ m) * (n.choose m : ℂ) * (k : ℂ) ^ (n - m) := by
  have h1 : ((k : ℂ) - I) = -I + (k : ℂ) := by ring
  have h2 : ((k : ℂ) + I) = I + (k : ℂ) := by ring
  rw [h1, h2, add_pow, add_pow, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  ring

theorem hasSum_main (n : ℕ) :
    HasSum (fun k : ℕ => (((k : ℂ) - I) ^ n - ((k : ℂ) + I) ^ n) /
        (k.factorial : ℂ))
      (∑ m ∈ range (n + 1), ((-Complex.I) ^ m - Complex.I ^ m) * (n.choose m : ℂ) *
        ((bell (n - m) : ℂ) * (Real.exp 1 : ℂ))) := by
  have hj : ∀ m ∈ range (n + 1),
      HasSum (fun k : ℕ => ((-I) ^ m - I ^ m) * (n.choose m : ℂ) *
        ((k : ℂ) ^ (n - m) / (k.factorial : ℂ)))
        (((-Complex.I) ^ m - Complex.I ^ m) * (n.choose m : ℂ) *
          ((bell (n - m) : ℂ) * (Real.exp 1 : ℂ))) := by
    intro m _
    exact (hasSum_bell (n - m)).mul_left _
  have h := hasSum_sum hj
  convert h using 1
  ext k
  rw [expand, sum_div]
  apply sum_congr rfl
  intro m _
  ring

theorem weighted (n : ℕ) :
    ∑ m ∈ range (n + 1), w m * (n.choose m : ℂ) * (bell (n - m) : ℂ) = ((a n : ℤ) : ℂ) := by
  set N := (n - 1) / 2 + 1 with hN
  have hsub : range (n + 1) ⊆ range (2 * (N + 1)) := by
    intro r hr
    simp only [mem_range] at hr ⊢
    omega
  have hzero : ∀ r ∈ range (2 * (N + 1)), r ∉ range (n + 1) →
      w r * (n.choose r : ℂ) * (bell (n - r) : ℂ) = 0 := by
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    rw [choose_eq_zero_of_lt (by omega)]
    simp
  have hlast : w (2 * N + 1) * (n.choose (2 * N + 1) : ℂ) * (bell (n - (2 * N + 1)) : ℂ) = 0 := by
    rw [choose_eq_zero_of_lt (by omega)]
    simp
  rw [sum_subset hsub hzero,
    odd_sum (fun r => w r * (n.choose r : ℂ) * (bell (n - r) : ℂ)) (fun t => by
      simp only [w_even, zero_mul]) (N + 1), sum_range_succ, hlast, add_zero]
  unfold a
  push_cast
  apply sum_congr rfl
  intro t _
  rw [w_odd]
  have e : n - (2 * t + 1) = n - 2 * t - 1 := by omega
  rw [e]

end A352905Aux

open OMA.S_oeis_a352905_c2 in
theorem A352905Aux.partOne : ∀ n : ℕ,
    ((a n : ℤ) : ℂ) = Complex.I / (2 * (Real.exp 1 : ℂ)) *
      ∑' k : ℕ, (((k : ℂ) - Complex.I) ^ n - ((k : ℂ) + Complex.I) ^ n) / (k.factorial : ℂ) := by
  intro n
  rw [(A352905Aux.hasSum_main n).tsum_eq, ← A352905Aux.weighted n, mul_sum]
  apply sum_congr rfl
  intro m _
  have hE : (Real.exp 1 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos 1).ne'
  unfold A352905Aux.w
  field_simp


namespace A352905C2

open PowerSeries Finset OMA.S_oeis_a352905_c2

lemma hasSubstE : HasSubst (exp ℚ - 1 : ℚ⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (by simp [constantCoeff_exp])

lemma stir (n : ℕ) : ∀ m : ℕ,
    (n.factorial : ℚ) * coeff n ((exp ℚ - 1) ^ m) = (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) := by
  induction n with
  | zero =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, map_sub, constantCoeff_exp, map_one]
      simp
  | succ n ih =>
    intro m
    cases m with
    | zero => simp [coeff_one]
    | succ m =>
      have hd : d⁄dX ℚ ((exp ℚ - 1) ^ (m + 1)) =
          C ((m : ℚ) + 1) * ((exp ℚ - 1) ^ (m + 1) + (exp ℚ - 1) ^ m) := by
        rw [Derivation.leibniz_pow, map_sub, derivative_exp, Derivation.map_one_eq_zero, sub_zero,
          Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, ← map_natCast (C (R := ℚ))]
        push_cast
        ring
      have h := congrArg (coeff n) hd
      rw [coeff_derivative, coeff_C_mul, map_add] at h
      have h1 := ih (m + 1)
      have h2 := ih m
      rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ n, Nat.factorial_succ m]
      rw [Nat.factorial_succ m] at h1
      push_cast at h1 h2 h ⊢
      linear_combination (n.factorial : ℚ) * h + ((m : ℚ) + 1) * h1 + ((m : ℚ) + 1) * h2

lemma coeff_G (n : ℕ) :
    (n.factorial : ℚ) * coeff n ((exp ℚ).subst (exp ℚ - 1 : ℚ⟦X⟧)) = (bell n : ℚ) := by
  rw [coeff_subst' hasSubstE, finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · rw [mul_sum, bell]
    push_cast
    refine sum_congr rfl fun m _ => ?_
    rw [coeff_exp, smul_eq_mul]
    have := stir n m
    have hm : (m.factorial : ℚ) ≠ 0 := by positivity
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    field_simp
    linear_combination this
  · intro m hm
    simp only [Function.mem_support, coe_range, Set.mem_Iio] at hm ⊢
    by_contra hlt
    apply hm
    have := stir n m
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)] at this
    have hn : (n.factorial : ℚ) ≠ 0 := by positivity
    have hc : coeff n ((exp ℚ - 1) ^ m) = 0 := by
      simpa [hn] using this
    simp [hc]

/-- i! times the coefficient of x^i in sin. -/
lemma coeff_sin' (i : ℕ) : (i.factorial : ℚ) * coeff i (PowerSeries.sin ℚ) =
    if Even i then 0 else (-1) ^ (i / 2) := by
  rw [PowerSeries.sin, coeff_mk]
  split_ifs
  · simp
  · have : (i.factorial : ℚ) ≠ 0 := by positivity
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    field_simp

lemma pair_sum (F : ℕ → ℚ) (N : ℕ) :
    ∑ r ∈ range (2 * N), F r = ∑ t ∈ range N, (F (2 * t) + F (2 * t + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

lemma b_eq (n : ℕ) : b n = ((a n : ℤ) : ℚ) := by
  have h1 : b n = ∑ i ∈ range (n + 1), (n.choose i : ℚ) *
      (if Even i then 0 else (-1) ^ (i / 2)) * (bell (n - i) : ℚ) := by
    rw [b, egf, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by simp at hi; omega
    rw [← coeff_sin', ← coeff_G, ← Nat.choose_mul_factorial_mul_factorial hi']
    push_cast
    ring
  set N := (n - 1) / 2 + 1 with hN
  have hsub : range (n + 1) ⊆ range (2 * (N + 1)) := by
    intro r hr
    simp only [mem_range] at hr ⊢
    omega
  rw [h1, sum_subset hsub (fun r _ hr => by
      simp only [mem_range, not_lt] at hr
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp), pair_sum, sum_range_succ, a]
  have hE : ∀ t : ℕ, Even (2 * t) := fun t => even_two_mul t
  have hO : ∀ t : ℕ, ¬ Even (2 * t + 1) := fun t => by simp
  simp only [hE, hO, if_true, if_false, mul_zero, zero_mul, zero_add]
  push_cast
  rw [Nat.choose_eq_zero_of_lt (show n < 2 * N + 1 by omega), Nat.cast_zero, zero_mul, zero_mul,
    add_zero]
  refine sum_congr rfl fun t _ => ?_
  rw [show (2 * t + 1) / 2 = t by omega, show n - (2 * t + 1) = n - 2 * t - 1 by omega]
  ring

end A352905C2

open A352905Aux A352905C2 OMA.S_oeis_a352905_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a352905_c2.main := by
  refine ⟨partOne, b_eq, fun n => ?_⟩
  rw [b_eq, ← partOne n]
  push_cast
  rfl
