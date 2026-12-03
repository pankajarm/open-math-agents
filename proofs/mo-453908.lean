import OMAStatements.S_mo_453908
import Mathlib

namespace OMA.P453908
open OMA.S_mo_453908 Complex Finset

theorem cpow_mul_pow (s : ℂ) (hs : 0 < s.re) (x : ℝ) (j : ℕ) :
    (x : ℂ) ^ (s - 1) * (x : ℂ) ^ j = (x : ℂ) ^ (s + j - 1) := by
  rcases j with _ | j
  · simp
  by_cases hx : (x : ℂ) = 0
  · rw [hx, zero_pow (by omega), mul_zero, zero_cpow]
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · rw [show s + ((j + 1 : ℕ) : ℂ) - 1 = (s - 1) + ((j + 1 : ℕ) : ℂ) by ring,
      cpow_add _ _ hx, cpow_natCast]

theorem integrable_term (s : ℂ) (hs : 0 < s.re) (a : ℝ) (c d : ℝ) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * Complex.exp (I * a * x))
      MeasureTheory.volume c d := by
  refine (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).mul_continuousOn ?_
  exact Continuous.continuousOn (by fun_prop)

theorem part1 (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    transform s a k = ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j * scaledLower (s+j) a := by
  unfold transform scaledLower
  have hpt : ∀ x : ℝ, (x : ℂ) ^ (s-1) * (1-(x : ℂ)) ^ k * Complex.exp (I * a * x) =
      ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j *
        ((x : ℂ) ^ (s + j - 1) * Complex.exp (I * a * x)) := by
    intro x
    rw [show (1 - (x:ℂ)) = -(x:ℂ) + 1 by ring, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← cpow_mul_pow s hs x j, neg_pow]
    simp only [one_pow, mul_one]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
  · intro j _
    refine IntervalIntegrable.const_mul ?_ _
    have := integrable_term (s + j) (by simp; positivity) a 0 1
    exact this

theorem norm_le_shift (s : ℂ) (hs : 0 ≤ s.re) (c d : ℝ) (hc : 0 ≤ c) (hcd : c ≤ d) :
    ‖s + c‖ ≤ ‖s + d‖ := by
  have h1 : ‖s + c‖ ^ 2 ≤ ‖s + d‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h1

theorem gamma_shift (s : ℂ) (hs : 0 < s.re) (m : ℕ) :
    Gamma (s + m) = Gamma s * ∏ j ∈ range m, (s + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, show s + ((m + 1 : ℕ) : ℂ) = (s + m) + 1 by push_cast; ring,
      Gamma_add_one _ ?_, ih]
    · ring
    · intro h
      have := congrArg Complex.re h
      simp at this; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

theorem beta_nat (s : ℂ) (hs : 0 < s.re) (m : ℕ) :
    betaIntegral (m + 1) s = m.factorial / ∏ j ∈ range (m + 1), (s + j) := by
  have h := Gamma_mul_Gamma_eq_betaIntegral (s := (m + 1 : ℂ)) (t := s) (by simp; positivity) hs
  rw [Gamma_nat_eq_factorial, show (m + 1 : ℂ) + s = s + ((m + 1 : ℕ) : ℂ) by push_cast; ring,
    gamma_shift s hs] at h
  have hG := Gamma_ne_zero_of_re_pos hs
  have hP : ∏ j ∈ range (m + 1), (s + j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ h
    have := congrArg Complex.re h
    simp at this; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  field_simp
  have key : Gamma s * (m.factorial : ℂ) = Gamma s * ((∏ j ∈ range (m + 1), (s + j)) * betaIntegral (↑m + 1) s) := by
    rw [mul_comm (Gamma s) (m.factorial : ℂ), h]; ring
  have := mul_left_cancel₀ hG key
  rw [this]; ring


theorem exp_hasSum (z : ℂ) : HasSum (fun n => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

noncomputable def G (s : ℂ) (a : ℝ) (k : ℕ) : ℂ :=
  ∫ x : ℝ in 0..1, (x : ℂ) ^ k * (1 - (x : ℂ)) ^ (s - 1) * Complex.exp (-(I * a * x))

theorem stepA (s : ℂ) (a : ℝ) (k : ℕ) : transform s a k = Complex.exp (I * a) * G s a k := by
  unfold transform G
  rw [← intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => (x : ℂ) ^ (s-1) * (1-(x : ℂ)) ^ k * Complex.exp (I * a * x)) (a := 0) (b := 1) 1
  rw [show (1:ℝ) - 1 = 0 by norm_num, show (1:ℝ) - 0 = 1 by norm_num] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun x _ => ?_
  push_cast
  rw [show I * (a : ℂ) * (1 - (x : ℂ)) = I * a + -(I * a * x) by ring, Complex.exp_add]
  ring

noncomputable def F (s : ℂ) (a : ℝ) (k : ℕ) (n : ℕ) (x : ℝ) : ℂ :=
  ((-(I * a)) ^ n / (n.factorial : ℂ)) * ((x : ℂ) ^ (k + n) * (1 - (x : ℂ)) ^ (s - 1))

theorem stepB (s : ℂ) (hs : 0 < s.re) (a : ℝ) (k : ℕ) :
    HasSum (fun n => ∫ x : ℝ in 0..1, F s a k n x) (G s a k) := by
  unfold G
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n x => |a| ^ n / (n.factorial : ℝ) * (1 - x) ^ (s.re - 1)) ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (by unfold F; fun_prop : Measurable (F s a k n)).aestronglyMeasurable
  · intro n
    have h1 : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 1 := by
      simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
    filter_upwards [h1] with x hx1 hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx2 : 0 < 1 - x := by
      rcases lt_or_eq_of_le hx.2 with h | h
      · linarith
      · exact absurd h hx1
    unfold F
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_natCast, norm_pow, Complex.norm_real,
      show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hx2]
    simp only [Real.norm_eq_abs, sub_re, one_re]
    have : |x| ^ (k + n) ≤ 1 := by
      rw [abs_of_pos hx.1]; exact pow_le_one₀ hx.1.le hx.2
    have h0 : 0 ≤ (1 - x) ^ (s.re - 1) := Real.rpow_nonneg hx2.le _
    have h3 : 0 ≤ |a| ^ n / (n.factorial : ℝ) := by positivity
    calc |a| ^ n / (n.factorial : ℝ) * (|x| ^ (k + n) * (1 - x) ^ (s.re - 1))
        ≤ |a| ^ n / (n.factorial : ℝ) * (1 * (1 - x) ^ (s.re - 1)) := by gcongr
      _ = _ := by ring
  · refine Filter.Eventually.of_forall fun x _ => ?_
    exact (Real.summable_pow_div_factorial |a|).mul_right _
  · have : (fun x : ℝ => ∑' n, |a| ^ n / (n.factorial : ℝ) * (1 - x) ^ (s.re - 1)) =
        fun x => (∑' n, |a| ^ n / (n.factorial : ℝ)) * (1 - x) ^ (s.re - 1) := by
      funext x; rw [tsum_mul_right]
    rw [this]
    refine IntervalIntegrable.const_mul ?_ _
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := s.re - 1) (by linarith)).comp_sub_left 1
    simp only [sub_zero, sub_self] at h
    exact h.symm
  · refine Filter.Eventually.of_forall fun x _ => ?_
    have := (exp_hasSum (-(I * a * x))).mul_left ((x : ℂ) ^ k * (1 - (x : ℂ)) ^ (s - 1))
    have e : (fun n => F s a k n x) = fun i => (x : ℂ) ^ k * (1 - (x : ℂ)) ^ (s - 1) *
        ((-(I * a * x)) ^ i / (i.factorial : ℂ)) := by
      funext n
      unfold F
      rw [show -(I * (a : ℂ) * x) = (-(I * a)) * x by ring, mul_pow, pow_add]
      ring
    rw [e]; exact this

theorem stepC (s : ℂ) (hs : 0 < s.re) (a : ℝ) (k n : ℕ) :
    ‖∫ x : ℝ in 0..1, F s a k n x‖ = |a| ^ n / (n.factorial : ℝ) *
      ((k + n).factorial / ∏ j ∈ range (k + n + 1), ‖s + (j : ℂ)‖) := by
  unfold F
  rw [intervalIntegral.integral_const_mul]
  have hb : (∫ x : ℝ in 0..1, (x : ℂ) ^ (k + n) * (1 - (x : ℂ)) ^ (s - 1)) =
      betaIntegral (((k + n : ℕ) : ℂ) + 1) s := by
    unfold betaIntegral
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show ((k + n : ℕ) : ℂ) + 1 - 1 = ((k + n : ℕ) : ℂ) by ring, cpow_natCast]
  rw [hb, beta_nat s hs, norm_mul, norm_div, norm_div, norm_pow, norm_neg, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_natCast, Complex.norm_natCast,
    norm_prod, Real.norm_eq_abs]

theorem stepD (s : ℂ) (hs : 0 < s.re) (a : ℝ) (k n : ℕ) :
    |a| ^ n / (n.factorial : ℝ) *
      ((k + n).factorial / ∏ j ∈ range (k + n + 1), ‖s + (j : ℂ)‖) ≤
    (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖) *
      (((n + k).choose k : ℝ) * (|a| / ‖s + (k : ℂ) + 1‖) ^ n) := by
  set q := ‖s + (k : ℂ) + 1‖ with hq
  have hpos : ∀ j : ℕ, 0 < ‖s + (j : ℂ)‖ := by
    intro j
    rw [norm_pos_iff]
    intro h
    have := congrArg Complex.re h
    simp at this; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hqpos : 0 < q := by
    have := hpos (k + 1); rw [hq]; push_cast at this; rwa [add_assoc]
  set P1 := ∏ j ∈ range (k+1), ‖s + (j : ℂ)‖
  set P2 := ∏ i ∈ range n, ‖s + ((k + 1 + i : ℕ) : ℂ)‖
  have hP1 : 0 < P1 := Finset.prod_pos fun j _ => hpos j
  have hsplit : ∏ j ∈ range (k + n + 1), ‖s + (j : ℂ)‖ = P1 * P2 := by
    rw [show k + n + 1 = (k + 1) + n by ring, Finset.prod_range_add]
  have hP2 : q ^ n ≤ P2 := by
    rw [← Finset.card_range n, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => hqpos.le) fun i _ => ?_
    rw [hq]
    have := norm_le_shift s hs.le ((k : ℝ) + 1) ((k : ℝ) + 1 + i) (by positivity) (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
    push_cast at this ⊢
    rwa [← add_assoc] at this
  have hfac : ((k + n).factorial : ℝ) = (k.factorial : ℝ) * ((n + k).choose k) * n.factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial n k
    rw [add_comm k n]
    exact_mod_cast (by rw [← this]; ring : (n + k).factorial = k.factorial * (n + k).choose k * n.factorial)
  rw [hsplit, hfac, div_pow]
  have hn : (0 : ℝ) < n.factorial := by positivity
  have hN : 0 ≤ (k.factorial : ℝ) / P1 * ((n + k).choose k : ℝ) * |a| ^ n := by positivity
  calc |a| ^ n / (n.factorial : ℝ) * ((k.factorial : ℝ) * ((n + k).choose k) * n.factorial / (P1 * P2))
      = ((k.factorial : ℝ) / P1 * ((n + k).choose k : ℝ) * |a| ^ n) / P2 := by
        field_simp
    _ ≤ ((k.factorial : ℝ) / P1 * ((n + k).choose k : ℝ) * |a| ^ n) / q ^ n :=
        div_le_div_of_nonneg_left hN (by positivity) hP2
    _ = _ := by ring

end OMA.P453908

open OMA.S_mo_453908 OMA.P453908 Complex Finset in
theorem OMA.solution : type_of% @OMA.S_mo_453908.main := by
  intro s a k hs
  refine ⟨part1 s a k hs, fun ha => ?_⟩
  have hqpos : 0 < ‖s + (k : ℂ) + 1‖ := lt_of_le_of_lt (abs_nonneg a) ha
  have hr0 : 0 ≤ |a| / ‖s + (k : ℂ) + 1‖ := by positivity
  have hr1 : |a| / ‖s + (k : ℂ) + 1‖ < 1 := (div_lt_one hqpos).mpr ha
  have hrn : ‖|a| / ‖s + (k : ℂ) + 1‖‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hB := stepB s hs a k
  have hsum2 := (summable_choose_mul_geometric_of_norm_lt_one k hrn).mul_left
    ((k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖))
  have hle : ∀ n, ‖∫ x : ℝ in 0..1, F s a k n x‖ ≤
      (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖) *
        (((n + k).choose k : ℝ) * (|a| / ‖s + (k : ℂ) + 1‖) ^ n) := by
    intro n; rw [stepC s hs]; exact stepD s hs a k n
  have hsumN : Summable (fun n => ‖∫ x : ℝ in 0..1, F s a k n x‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hsum2
  have hE : ‖Complex.exp (I * a)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I a
  calc ‖transform s a k‖ = ‖G s a k‖ := by rw [stepA, norm_mul, hE, one_mul]
    _ = ‖∑' n, ∫ x : ℝ in 0..1, F s a k n x‖ := by rw [hB.tsum_eq]
    _ ≤ ∑' n, ‖∫ x : ℝ in 0..1, F s a k n x‖ := norm_tsum_le_tsum_norm hsumN
    _ ≤ ∑' n, (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖) *
        (((n + k).choose k : ℝ) * (|a| / ‖s + (k : ℂ) + 1‖) ^ n) :=
          Summable.tsum_le_tsum hle hsumN hsum2
    _ = (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖) *
        (1 / (1 - |a| / ‖s + (k : ℂ) + 1‖) ^ (k + 1)) := by
          rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one k hrn]
    _ = _ := by ring
