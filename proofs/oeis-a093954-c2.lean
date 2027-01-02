import OMAStatements.S_oeis_a093954_c2
import Mathlib

/-! Proof of oeis-a093954-c2. Part (i) is the proof on upstream main (first merged in PR #102552 by
@Interne52105110, file last merged in PR #299148 by @scsa007316), copied with renamed namespaces
(namespace A093954Old). Parts (ii) to (vi) are new here (namespace A093954Int): the partial sums of
(-1)^k/(4k+1) and (-1)^k/(4k+3) as integrals over [0,1] of geometric sums, explicit
antiderivatives of 1/(1+x^4) and x^2/(1+x^4) built from arctan(sqrt 2 x + 1) + arctan(sqrt 2 x - 1)
and log P - log Q, the pair sums, and the antiderivative 2 F(sqrt(tan x)) of sqrt(tan x). -/


namespace A093954Old

open Real

/-! ### The coefficients -/

/-- The Taylor coefficients of `cosh t / cosh (2 t)`: `c j = (-1)^j E_j / (2 j)!`. -/
noncomputable def c (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (OMA.S_oeis_a093954_c2.E j : ℝ) / ((2 * j).factorial : ℝ)

/-- The truncated series of `cosh`. -/
noncomputable def Ct (r : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range r, x ^ (2 * i) / ((2 * i).factorial : ℝ)

/-- The Taylor polynomial of `cosh t / cosh (2 t)`. -/
noncomputable def P (K : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range K, c j * t ^ (2 * j)

theorem E_rec (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      ((Nat.choose (2 * n) (2 * j) : ℤ) * (-4) ^ (n - j) * OMA.S_oeis_a093954_c2.E j) = (-1) ^ n := by
  have h := OMA.S_oeis_a093954_c2.E.eq_1 n
  have h2 := Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ((Nat.choose (2 * n) (2 * j) : ℤ) * (-4) ^ (n - j) * OMA.S_oeis_a093954_c2.E j)) n
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
  rw [← h2]
  rw [h]
  ring

theorem coef (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), c j * ((4 : ℝ) ^ (n - j) / ((2 * (n - j)).factorial : ℝ))
      = 1 / ((2 * n).factorial : ℝ) := by
  have h := E_rec n
  have hR : ∑ j ∈ Finset.range (n + 1),
      (((Nat.choose (2 * n) (2 * j) : ℤ) : ℝ) * (-4 : ℝ) ^ (n - j)
        * (OMA.S_oeis_a093954_c2.E j : ℝ)) = (-1 : ℝ) ^ n := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at this
    exact this
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (((Nat.choose (2 * n) (2 * j) : ℤ) : ℝ) * (-4 : ℝ) ^ (n - j)
        * (OMA.S_oeis_a093954_c2.E j : ℝ))
      = ((2 * n).factorial : ℝ) * (-1 : ℝ) ^ n
        * (c j * ((4 : ℝ) ^ (n - j) / ((2 * (n - j)).factorial : ℝ))) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (((Nat.choose (2 * n) (2 * j) : ℤ)) : ℝ)
        = ((2 * n).factorial : ℝ) / (((2 * j).factorial : ℝ) * ((2 * (n - j)).factorial : ℝ)) := by
      have h1 : ((Nat.choose (2 * n) (2 * j) : ℕ) : ℝ)
          = ((2 * n).factorial : ℝ) / (((2 * j).factorial : ℝ) * ((2 * n - 2 * j).factorial : ℝ)) :=
        Nat.cast_choose ℝ (by omega)
      have h2 : 2 * n - 2 * j = 2 * (n - j) := by omega
      rw [h2] at h1
      exact_mod_cast h1
    have hs : (-4 : ℝ) ^ (n - j) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ j * (4 : ℝ) ^ (n - j) := by
      have e1 : (-4 : ℝ) = (-1) * 4 := by norm_num
      rw [e1, mul_pow]
      congr 1
      have e2 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjn]
      rw [e2, mul_assoc, ← mul_pow]
      norm_num
    have hf1 : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((2 * (n - j)).factorial : ℝ) ≠ 0 := by positivity
    rw [hch, hs]
    unfold c
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hR
  have hf : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have hpm : (-1 : ℝ) ^ n ≠ 0 := by positivity
  have hfin : ((2 * n).factorial : ℝ) * (∑ j ∈ Finset.range (n + 1),
      c j * ((4 : ℝ) ^ (n - j) / ((2 * (n - j)).factorial : ℝ))) = 1 := by
    have h3 : (-1 : ℝ) ^ n * (((2 * n).factorial : ℝ) * (∑ j ∈ Finset.range (n + 1),
        c j * ((4 : ℝ) ^ (n - j) / ((2 * (n - j)).factorial : ℝ)))) = (-1 : ℝ) ^ n * 1 := by
      rw [mul_one]
      linarith [hR]
    exact mul_left_cancel₀ hpm h3
  rw [eq_div_iff hf]
  linarith [hfin]

/-- The polynomial part of `cosh (2 t) * P K t` up to degree `2 K - 2` is the truncation of
`cosh t`. -/
theorem poly_id (K : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range K, c j * t ^ (2 * j) * Ct (K - j) (2 * t) = Ct K t := by
  unfold Ct
  have h1 : ∀ j ∈ Finset.range K,
      c j * t ^ (2 * j) * ∑ i ∈ Finset.range (K - j), (2 * t) ^ (2 * i) / ((2 * i).factorial : ℝ)
      = ∑ i ∈ Finset.range (K - j),
          c j * t ^ (2 * j) * ((2 * t) ^ (2 * i) / ((2 * i).factorial : ℝ)) := by
    intro j _
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_range_diag_flip K
    (fun j i => c j * t ^ (2 * j) * ((2 * t) ^ (2 * i) / ((2 * i).factorial : ℝ)))]
  apply Finset.sum_congr rfl
  intro n _
  have h2 : ∀ j ∈ Finset.range (n + 1),
      c j * t ^ (2 * j) * ((2 * t) ^ (2 * (n - j)) / ((2 * (n - j)).factorial : ℝ))
      = t ^ (2 * n) * (c j * ((4 : ℝ) ^ (n - j) / ((2 * (n - j)).factorial : ℝ))) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 : t ^ (2 * n) = t ^ (2 * j) * t ^ (2 * (n - j)) := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : (2 * t) ^ (2 * (n - j)) = (4 : ℝ) ^ (n - j) * t ^ (2 * (n - j)) := by
      rw [mul_pow, pow_mul]
      norm_num
    rw [e1, e2]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, coef n]
  ring

/-! ### The tail of the series of `cosh` -/

theorem cosh_tail (r : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    |cosh x - Ct r x| ≤ x ^ (2 * r) * cosh x := by
  have hs := Real.hasSum_cosh x
  have hsum := hs.summable
  have h1 := hsum.sum_add_tsum_nat_add r
  rw [hs.tsum_eq] at h1
  have h2 : cosh x - Ct r x = ∑' i : ℕ, x ^ (2 * (i + r)) / ((2 * (i + r)).factorial : ℝ) := by
    unfold Ct
    linarith [h1]
  have hterm : ∀ i : ℕ, x ^ (2 * (i + r)) / ((2 * (i + r)).factorial : ℝ)
      ≤ x ^ (2 * r) * (x ^ (2 * i) / ((2 * i).factorial : ℝ)) := by
    intro i
    have e : x ^ (2 * (i + r)) = x ^ (2 * r) * x ^ (2 * i) := by
      rw [← pow_add]
      congr 1
      ring
    rw [e, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le (by omega)
  have hnn : ∀ i : ℕ, 0 ≤ x ^ (2 * (i + r)) / ((2 * (i + r)).factorial : ℝ) := by
    intro i
    positivity
  have hsum2 : Summable (fun i : ℕ => x ^ (2 * (i + r)) / ((2 * (i + r)).factorial : ℝ)) :=
    (summable_nat_add_iff r).mpr hsum
  have hsum3 : Summable (fun i : ℕ => x ^ (2 * r) * (x ^ (2 * i) / ((2 * i).factorial : ℝ))) :=
    hsum.mul_left _
  have h3 : ∑' i : ℕ, x ^ (2 * (i + r)) / ((2 * (i + r)).factorial : ℝ)
      ≤ x ^ (2 * r) * cosh x := by
    have h4 := hsum2.tsum_le_tsum hterm hsum3
    rw [tsum_mul_left, hs.tsum_eq] at h4
    exact h4
  rw [h2, abs_of_nonneg (tsum_nonneg hnn)]
  exact h3

/-- The constant in the pointwise bound. -/
noncomputable def CK (K : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range K, |c j| * (4 : ℝ) ^ (K - j)

theorem CK_nonneg (K : ℕ) : 0 ≤ CK K := by
  unfold CK
  have : 0 ≤ ∑ j ∈ Finset.range K, |c j| * (4 : ℝ) ^ (K - j) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  linarith

/-- Pointwise bound for the Taylor remainder of `cosh t / cosh (2 t)`. -/
theorem main_bound (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    |cosh t / cosh (2 * t) - P K t| ≤ CK K * t ^ (2 * K) := by
  have hc2 : 0 < cosh (2 * t) := cosh_pos _
  have hle : cosh t ≤ cosh (2 * t) := by
    rw [cosh_le_cosh, abs_of_nonneg ht, abs_of_nonneg (by linarith)]
    linarith
  have hsplit : cosh t - cosh (2 * t) * P K t
      = (cosh t - Ct K t)
        - ∑ j ∈ Finset.range K, c j * t ^ (2 * j) * (cosh (2 * t) - Ct (K - j) (2 * t)) := by
    have h1 := poly_id K t
    unfold P
    rw [Finset.mul_sum]
    have h2 : ∑ j ∈ Finset.range K, c j * t ^ (2 * j) * (cosh (2 * t) - Ct (K - j) (2 * t))
        = ∑ j ∈ Finset.range K, cosh (2 * t) * (c j * t ^ (2 * j))
          - ∑ j ∈ Finset.range K, c j * t ^ (2 * j) * Ct (K - j) (2 * t) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h2, h1]
    ring
  have hb1 : |cosh t - Ct K t| ≤ t ^ (2 * K) * cosh (2 * t) := by
    have h := cosh_tail K t ht
    have h' : t ^ (2 * K) * cosh t ≤ t ^ (2 * K) * cosh (2 * t) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  have hb2 : |∑ j ∈ Finset.range K, c j * t ^ (2 * j) * (cosh (2 * t) - Ct (K - j) (2 * t))|
      ≤ ∑ j ∈ Finset.range K, |c j| * (4 : ℝ) ^ (K - j) * (t ^ (2 * K) * cosh (2 * t)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    have h := cosh_tail (K - j) (2 * t) (by linarith)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ (2 * j))]
    have e : t ^ (2 * j) * ((2 * t) ^ (2 * (K - j))) = (4 : ℝ) ^ (K - j) * t ^ (2 * K) := by
      have e1 : t ^ (2 * K) = t ^ (2 * j) * t ^ (2 * (K - j)) := by
        rw [← pow_add]
        congr 1
        omega
      have e2 : (2 * t) ^ (2 * (K - j)) = (4 : ℝ) ^ (K - j) * t ^ (2 * (K - j)) := by
        rw [mul_pow, pow_mul]
        norm_num
      rw [e1, e2]
      ring
    calc |c j| * t ^ (2 * j) * |cosh (2 * t) - Ct (K - j) (2 * t)|
        ≤ |c j| * t ^ (2 * j) * ((2 * t) ^ (2 * (K - j)) * cosh (2 * t)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = |c j| * (t ^ (2 * j) * (2 * t) ^ (2 * (K - j))) * cosh (2 * t) := by ring
      _ = |c j| * (4 : ℝ) ^ (K - j) * (t ^ (2 * K) * cosh (2 * t)) := by
          rw [e]
          ring
  have hnum : |cosh t - cosh (2 * t) * P K t| ≤ CK K * t ^ (2 * K) * cosh (2 * t) := by
    rw [hsplit]
    have h3 := abs_sub (cosh t - Ct K t)
      (∑ j ∈ Finset.range K, c j * t ^ (2 * j) * (cosh (2 * t) - Ct (K - j) (2 * t)))
    have h4 : CK K * t ^ (2 * K) * cosh (2 * t)
        = t ^ (2 * K) * cosh (2 * t)
          + ∑ j ∈ Finset.range K, |c j| * (4 : ℝ) ^ (K - j) * (t ^ (2 * K) * cosh (2 * t)) := by
      unfold CK
      rw [← Finset.sum_mul]
      ring
    rw [h4]
    linarith
  have heq : cosh t / cosh (2 * t) - P K t = (cosh t - cosh (2 * t) * P K t) / cosh (2 * t) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hc2, div_le_iff₀ hc2]
  exact hnum


/-! ### Integrals against `exp (-N t)` -/

/-- The integrand `cosh t / cosh (2 t)`. -/
noncomputable def f (t : ℝ) : ℝ := cosh t / cosh (2 * t)

theorem f_nonneg (t : ℝ) : 0 ≤ f t := by
  unfold f
  exact div_nonneg (cosh_pos t).le (cosh_pos _).le

theorem f_le_one (t : ℝ) (ht : 0 ≤ t) : f t ≤ 1 := by
  unfold f
  rw [div_le_one (cosh_pos _), cosh_le_cosh, abs_of_nonneg ht, abs_of_nonneg (by linarith)]
  linarith

theorem f_cont : Continuous f := by
  unfold f
  exact Real.continuous_cosh.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
    (fun t => (cosh_pos _).ne')

theorem int_pow (n : ℕ) (N : ℝ) (hN : 0 < N) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ n * exp (-(N * t)) = (n.factorial : ℝ) / N ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := N) (by positivity) hN
  have e1 : ∀ t : ℝ, t ^ ((n : ℝ) + 1 - 1) * exp (-(N * t)) = t ^ n * exp (-(N * t)) := by
    intro t
    rw [add_sub_cancel_right, Real.rpow_natCast]
  simp only [e1] at h
  rw [h, Real.Gamma_nat_eq_factorial]
  have e2 : (1 / N) ^ ((n : ℝ) + 1) = 1 / N ^ (n + 1) := by
    have e3 : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e3, Real.rpow_natCast, one_div_pow]
  rw [e2]
  ring

theorem integrable_pow (n : ℕ) (N : ℝ) (hN : 0 < N) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ n * exp (-(N * t))) (Set.Ioi 0) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := N) hn one_pos hN
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only []
  rw [Real.rpow_natCast, Real.rpow_one, neg_mul]

theorem integrable_exp (N : ℝ) (hN : 0 < N) :
    MeasureTheory.IntegrableOn (fun t : ℝ => exp (-(N * t))) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -N) (by linarith) 0
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only []
  rw [neg_mul]

/-- The antiderivative of `f`. -/
noncomputable def G (t : ℝ) : ℝ := arctan (sqrt 2 * sinh t) / sqrt 2

theorem G_deriv (x : ℝ) : HasDerivAt G (f x) x := by
  have h1 : HasDerivAt (fun t : ℝ => sqrt 2 * sinh t) (sqrt 2 * cosh x) x :=
    (Real.hasDerivAt_sinh x).const_mul _
  have h2 := h1.arctan
  have h3 := h2.div_const (sqrt 2)
  have hs : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : sqrt 2 ≠ 0 := by positivity
  have hc : cosh (2 * x) = 1 + 2 * sinh x ^ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hval : f x = 1 / (1 + (sqrt 2 * sinh x) ^ 2) * (sqrt 2 * cosh x) / sqrt 2 := by
    unfold f
    rw [hc, mul_pow, hs]
    have hpos : (0 : ℝ) < 1 + 2 * sinh x ^ 2 := by positivity
    field_simp
  rw [hval]
  exact h3

theorem G_lim : Filter.Tendsto G Filter.atTop (nhds (π / 2 / sqrt 2)) := by
  have hsinh : Filter.Tendsto (fun t : ℝ => sinh t) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
    exact (Filter.eventually_ge_atTop 0).mono (fun t ht => Real.self_le_sinh_iff.mpr ht)
  have h1 : Filter.Tendsto (fun t : ℝ => sqrt 2 * sinh t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hsinh
  have h2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  exact h2.div_const (sqrt 2)

theorem f_integrable : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ)) (fun x _ => G_deriv x)
    (fun x _ => f_nonneg x) G_lim

theorem int_f : ∫ t in Set.Ioi (0 : ℝ), f t = π / (2 * sqrt 2) := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun x _ => G_deriv x) (fun x _ => f_nonneg x) G_lim
  rw [h]
  unfold G
  rw [Real.sinh_zero, mul_zero, Real.arctan_zero, zero_div, sub_zero, div_div]

theorem integrable_ef (N : ℝ) (hN : 0 ≤ N) :
    MeasureTheory.IntegrableOn (fun t : ℝ => exp (-(N * t)) * f t) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' f_integrable ?_ ?_
  · have hc : Continuous (fun t : ℝ => exp (-(N * t)) * f t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul f_cont
    exact hc.aestronglyMeasurable
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (f_nonneg t)]
    have he : exp (-(N * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ N * t := mul_nonneg hN ht0.le
      linarith
    exact mul_le_of_le_one_left (f_nonneg t) he

theorem integrable_eP (K : ℕ) (N : ℝ) (hN : 0 < N) :
    MeasureTheory.IntegrableOn (fun t : ℝ => exp (-(N * t)) * P K t) (Set.Ioi 0) := by
  have e : (fun t : ℝ => exp (-(N * t)) * P K t)
      = fun t : ℝ => ∑ j ∈ Finset.range K, c j * (t ^ (2 * j) * exp (-(N * t))) := by
    funext t
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  apply MeasureTheory.integrable_finsetSum
  intro j _
  exact (integrable_pow (2 * j) N hN).const_mul _

theorem int_P (K : ℕ) (N : ℝ) (hN : 0 < N) :
    ∫ t in Set.Ioi (0 : ℝ), exp (-(N * t)) * P K t
      = ∑ j ∈ Finset.range K,
          (-1 : ℝ) ^ j * (OMA.S_oeis_a093954_c2.E j : ℝ) / N ^ (2 * j + 1) := by
  have e : ∀ t : ℝ, exp (-(N * t)) * P K t
      = ∑ j ∈ Finset.range K, c j * (t ^ (2 * j) * exp (-(N * t))) := by
    intro t
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [e]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [MeasureTheory.integral_const_mul, int_pow (2 * j) N hN]
    unfold c
    have hf : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · intro j _
    exact (integrable_pow (2 * j) N hN).const_mul _

theorem remainder_bound (K : ℕ) (N : ℝ) (hN : 0 < N) :
    |∫ t in Set.Ioi (0 : ℝ), exp (-(N * t)) * (f t - P K t)|
      ≤ CK K * ((2 * K).factorial : ℝ) / N ^ (2 * K + 1) := by
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => CK K * (t ^ (2 * K) * exp (-(N * t)))) (Set.Ioi 0) :=
    (integrable_pow (2 * K) N hN).const_mul _
  have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ‖exp (-(N * t)) * (f t - P K t)‖ ≤ CK K * (t ^ (2 * K) * exp (-(N * t))) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have hb := main_bound K t ht0.le
    unfold f
    calc exp (-(N * t)) * |cosh t / cosh (2 * t) - P K t|
        ≤ exp (-(N * t)) * (CK K * t ^ (2 * K)) :=
          mul_le_mul_of_nonneg_left hb (exp_pos _).le
      _ = CK K * (t ^ (2 * K) * exp (-(N * t))) := by ring
  have h := MeasureTheory.norm_integral_le_of_norm_le hint hae
  rw [Real.norm_eq_abs] at h
  refine le_trans h ?_
  rw [MeasureTheory.integral_const_mul, int_pow (2 * K) N hN]
  apply le_of_eq
  ring

/-- The expansion of the Laplace transform of `f`. -/
theorem T_expand (K : ℕ) (N : ℝ) (hN : 0 < N) :
    |(∫ t in Set.Ioi (0 : ℝ), exp (-(N * t)) * f t)
        - ∑ j ∈ Finset.range K,
            (-1 : ℝ) ^ j * (OMA.S_oeis_a093954_c2.E j : ℝ) / N ^ (2 * j + 1)|
      ≤ CK K * ((2 * K).factorial : ℝ) / N ^ (2 * K + 1) := by
  have h1 := MeasureTheory.integral_sub (integrable_ef N hN.le) (integrable_eP K N hN)
  have e : (fun t : ℝ => exp (-(N * t)) * (f t - P K t))
      = fun t : ℝ => exp (-(N * t)) * f t - exp (-(N * t)) * P K t := by
    funext t
    ring
  have h2 := remainder_bound K N hN
  rw [e, h1, int_P K N hN] at h2
  exact h2

/-! ### The tail of the series as a Laplace transform -/

theorem f_id (t : ℝ) :
    (1 - exp (-t) ^ 8) * f t = exp (-t) + exp (-t) ^ 3 - exp (-t) ^ 5 - exp (-t) ^ 7 := by
  unfold f
  rw [Real.cosh_eq, Real.cosh_eq]
  have e2 : exp (2 * t) = exp t * exp t := by
    rw [← Real.exp_add]
    ring_nf
  have e3 : exp (-(2 * t)) = exp (-t) * exp (-t) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e2, e3, Real.exp_neg]
  have hb : 0 < exp t := exp_pos t
  obtain ⟨b, hbdef⟩ : ∃ b, b = exp t := ⟨_, rfl⟩
  rw [← hbdef] at hb ⊢
  field_simp
  ring

theorem exp_shift (m : ℝ) (k : ℕ) (t : ℝ) :
    exp (-((8 * m + (k : ℝ)) * t)) = exp (-((8 * m) * t)) * exp (-t) ^ k := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem int_exp_shift (m : ℝ) (hm : 0 ≤ m) (k : ℕ) (hk : 0 < k) :
    ∫ t in Set.Ioi (0 : ℝ), exp (-((8 * m + (k : ℝ)) * t)) = 1 / (8 * m + (k : ℝ)) := by
  have hpos : (0 : ℝ) < 8 * m + (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith
  have h := integral_exp_mul_Ioi (a := -(8 * m + (k : ℝ))) (by linarith) 0
  have e : ∀ t : ℝ, exp (-(8 * m + (k : ℝ)) * t) = exp (-((8 * m + (k : ℝ)) * t)) := by
    intro t
    rw [neg_mul]
  simp only [e] at h
  rw [h, mul_zero, neg_zero, Real.exp_zero]
  field_simp

theorem T_diff (m : ℝ) (hm : 0 ≤ m) :
    (∫ t in Set.Ioi (0 : ℝ), exp (-((8 * m) * t)) * f t)
      - (∫ t in Set.Ioi (0 : ℝ), exp (-((8 * (m + 1)) * t)) * f t)
    = 1 / (8 * m + 1) + 1 / (8 * m + 3) - 1 / (8 * m + 5) - 1 / (8 * m + 7) := by
  have i1 := integrable_ef (8 * m) (by linarith)
  have i2 := integrable_ef (8 * (m + 1)) (by linarith)
  rw [← MeasureTheory.integral_sub i1 i2]
  have e : ∀ t : ℝ, exp (-((8 * m) * t)) * f t - exp (-((8 * (m + 1)) * t)) * f t
      = exp (-((8 * m + ((1 : ℕ) : ℝ)) * t)) + exp (-((8 * m + ((3 : ℕ) : ℝ)) * t))
        - exp (-((8 * m + ((5 : ℕ) : ℝ)) * t)) - exp (-((8 * m + ((7 : ℕ) : ℝ)) * t)) := by
    intro t
    have h8 : exp (-((8 * (m + 1)) * t)) = exp (-((8 * m) * t)) * exp (-t) ^ 8 := by
      have := exp_shift m 8 t
      rw [← this]
      congr 2
      push_cast
      ring
    rw [exp_shift m 1 t, exp_shift m 3 t, exp_shift m 5 t, exp_shift m 7 t, h8]
    have hid := f_id t
    have : exp (-((8 * m) * t)) * f t - exp (-((8 * m) * t)) * exp (-t) ^ 8 * f t
        = exp (-((8 * m) * t)) * ((1 - exp (-t) ^ 8) * f t) := by ring
    rw [this, hid]
    ring
  simp only [e]
  have j1 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((1 : ℕ) : ℝ)) * t))) (Set.Ioi 0) :=
    integrable_exp _ (by push_cast; linarith)
  have j3 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((3 : ℕ) : ℝ)) * t))) (Set.Ioi 0) :=
    integrable_exp _ (by push_cast; linarith)
  have j5 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((5 : ℕ) : ℝ)) * t))) (Set.Ioi 0) :=
    integrable_exp _ (by push_cast; linarith)
  have j7 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((7 : ℕ) : ℝ)) * t))) (Set.Ioi 0) :=
    integrable_exp _ (by push_cast; linarith)
  have j13 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((1 : ℕ) : ℝ)) * t)) + exp (-((8 * m + ((3 : ℕ) : ℝ)) * t)))
      (Set.Ioi 0) := j1.add j3
  have j135 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((1 : ℕ) : ℝ)) * t)) + exp (-((8 * m + ((3 : ℕ) : ℝ)) * t))
        - exp (-((8 * m + ((5 : ℕ) : ℝ)) * t))) (Set.Ioi 0) := j13.sub j5
  rw [MeasureTheory.integral_sub j135 j7,
    MeasureTheory.integral_sub j13 j5, MeasureTheory.integral_add j1 j3,
    int_exp_shift m hm 1 (by norm_num), int_exp_shift m hm 3 (by norm_num),
    int_exp_shift m hm 5 (by norm_num), int_exp_shift m hm 7 (by norm_num)]
  push_cast
  ring

theorem S_step (m : ℕ) :
    OMA.S_oeis_a093954_c2.S (4 * (m + 1)) - OMA.S_oeis_a093954_c2.S (4 * m)
      = 1 / (8 * (m : ℝ) + 1) + 1 / (8 * (m : ℝ) + 3) - 1 / (8 * (m : ℝ) + 5)
        - 1 / (8 * (m : ℝ) + 7) := by
  unfold OMA.S_oeis_a093954_c2.S
  rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have d0 : (4 * m) / 2 = 2 * m := by omega
  have d1 : (4 * m + 1) / 2 = 2 * m := by omega
  have d2 : (4 * m + 1 + 1) / 2 = 2 * m + 1 := by omega
  have d3 : (4 * m + 1 + 1 + 1) / 2 = 2 * m + 1 := by omega
  rw [d0, d1, d2, d3]
  have p0 : (-1 : ℝ) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  have p1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, p0]
    norm_num
  rw [p0, p1]
  push_cast
  ring

/-- The remainder of the series is the Laplace transform of `f` at `8 m`. -/
theorem T_eq (m : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), exp (-((8 * (m : ℝ)) * t)) * f t)
      = π / (2 * sqrt 2) - OMA.S_oeis_a093954_c2.S (4 * m) := by
  induction m with
  | zero =>
    have e : ∀ t : ℝ, exp (-((8 * ((0 : ℕ) : ℝ)) * t)) * f t = f t := by
      intro t
      simp
    simp only [e]
    rw [int_f]
    unfold OMA.S_oeis_a093954_c2.S
    simp
  | succ k ih =>
    have h1 := T_diff (k : ℝ) (Nat.cast_nonneg k)
    have h2 := S_step k
    have e : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [e]
    linarith

end A093954Old

theorem A093954Old.parent_sol : ∀ K : ℕ,
    Asymptotics.IsBigO Filter.atTop
      (fun m : ℕ => Real.pi / (2 * Real.sqrt 2) - OMA.S_oeis_a093954_c2.S (4 * m) -
        ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * (OMA.S_oeis_a093954_c2.E j : ℝ) / (2 * (4 * m : ℝ)) ^ (2 * j + 1))
      (fun m : ℕ => 1 / (m : ℝ) ^ (2 * K + 1)) := by
  intro K
  apply Asymptotics.IsBigO.of_bound
    (A093954Old.CK K * ((2 * K).factorial : ℝ) / (8 : ℝ) ^ (2 * K + 1))
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN : (0 : ℝ) < 8 * (m : ℝ) := by linarith
  have hT := A093954Old.T_eq m
  have hexp := A093954Old.T_expand K (8 * (m : ℝ)) hN
  have e1 : Real.pi / (2 * Real.sqrt 2) - OMA.S_oeis_a093954_c2.S (4 * m)
      - ∑ j ∈ Finset.range K,
          (-1 : ℝ) ^ j * (OMA.S_oeis_a093954_c2.E j : ℝ) / (2 * (4 * m : ℝ)) ^ (2 * j + 1)
      = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-((8 * (m : ℝ)) * t)) * A093954Old.f t)
        - ∑ j ∈ Finset.range K,
            (-1 : ℝ) ^ j * (OMA.S_oeis_a093954_c2.E j : ℝ) / (8 * (m : ℝ)) ^ (2 * j + 1) := by
    rw [hT]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    ring
  rw [e1, Real.norm_eq_abs, Real.norm_eq_abs]
  refine le_trans hexp ?_
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  rw [abs_of_nonneg (by positivity)]
  apply le_of_eq
  rw [mul_pow]
  field_simp

namespace A093954Int

open Real Filter Topology

noncomputable def P (x : ℝ) : ℝ := x ^ 2 + sqrt 2 * x + 1
noncomputable def Q (x : ℝ) : ℝ := x ^ 2 - sqrt 2 * x + 1
noncomputable def A (x : ℝ) : ℝ := arctan (sqrt 2 * x + 1) + arctan (sqrt 2 * x - 1)
noncomputable def L (x : ℝ) : ℝ := log (P x) - log (Q x)

lemma s2 : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s2pos : 0 < sqrt 2 := by positivity

lemma P_pos (x : ℝ) : 0 < P x := by
  unfold P; nlinarith [s2, sq_nonneg (sqrt 2 * x + 1), sq_nonneg x]
lemma Q_pos (x : ℝ) : 0 < Q x := by
  unfold Q; nlinarith [s2, sq_nonneg (sqrt 2 * x - 1), sq_nonneg x]
lemma PQ (x : ℝ) : P x * Q x = x ^ 4 + 1 := by
  unfold P Q; have := s2; nlinarith [this]

lemma A_deriv (x : ℝ) :
    HasDerivAt A (sqrt 2 * (x ^ 2 + 1) / (x ^ 4 + 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ => sqrt 2 * t + 1) (sqrt 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (sqrt 2)).add_const 1
  have h2 : HasDerivAt (fun t : ℝ => sqrt 2 * t - 1) (sqrt 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (sqrt 2)).sub_const 1
  have h := h1.arctan.add h2.arctan
  have hP := P_pos x; have hQ := Q_pos x; have hPQ := PQ x
  have e1 : 1 + (sqrt 2 * x + 1) ^ 2 = 2 * P x := by unfold P; nlinarith [s2]
  have e2 : 1 + (sqrt 2 * x - 1) ^ 2 = 2 * Q x := by unfold Q; nlinarith [s2]
  have key : 1 / (1 + (sqrt 2 * x + 1) ^ 2) * sqrt 2 + 1 / (1 + (sqrt 2 * x - 1) ^ 2) * sqrt 2 =
      sqrt 2 * (x ^ 2 + 1) / (x ^ 4 + 1) := by
    rw [e1, e2, ← hPQ]
    field_simp
    unfold P Q; ring
  rw [key] at h; exact h

lemma L_deriv (x : ℝ) :
    HasDerivAt L (2 * sqrt 2 * (1 - x ^ 2) / (x ^ 4 + 1)) x := by
  have hP := P_pos x; have hQ := Q_pos x; have hPQ := PQ x
  have h1 : HasDerivAt P (2 * x + sqrt 2) x := by
    unfold P
    have := (((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul (sqrt 2))).add_const 1
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt Q (2 * x - sqrt 2) x := by
    unfold Q
    have := (((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul (sqrt 2))).add_const 1
    exact this.congr_deriv (by simp)
  have h := (h1.log hP.ne').sub (h2.log hQ.ne')
  have key : (2 * x + sqrt 2) / P x - (2 * x - sqrt 2) / Q x =
      2 * sqrt 2 * (1 - x ^ 2) / (x ^ 4 + 1) := by
    rw [← hPQ]
    field_simp
    unfold P Q; nlinarith [s2]
  rw [key] at h; exact h

lemma A0 : A 0 = 0 := by
  unfold A; simp [arctan_neg]

lemma L0 : L 0 = 0 := by
  unfold L P Q; simp

lemma A_lim : Tendsto A atTop (𝓝 π) := by
  have h1 : Tendsto (fun t : ℝ => sqrt 2 * t + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop s2pos tendsto_id)
  have h2 : Tendsto (fun t : ℝ => sqrt 2 * t - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-1) (Tendsto.const_mul_atTop s2pos tendsto_id)
  have g := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have := (g.comp h1).add (g.comp h2)
  rw [show π = π / 2 + π / 2 by ring]
  exact this

lemma ratio_lim : Tendsto (fun x => P x / Q x) atTop (𝓝 1) := by
  have hlt : sqrt 2 < 3 / 2 := by nlinarith [s2, s2pos]
  have hup : Tendsto (fun x : ℝ => 8 * sqrt 2 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hz : Tendsto (fun x => 2 * sqrt 2 * x / Q x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have := Q_pos x; have := s2pos; positivity
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hQ := Q_pos x
      have hQ4 : x ^ 2 ≤ 4 * Q x := by unfold Q; nlinarith
      rw [div_le_div_iff₀ hQ (by linarith)]
      have := s2pos
      nlinarith
  have h := hz.const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards with x
  have hQ := Q_pos x
  field_simp
  unfold P Q; ring

lemma L_lim : Tendsto L atTop (𝓝 0) := by
  have h := (continuousAt_log one_ne_zero).tendsto.comp ratio_lim
  rw [log_one] at h
  refine h.congr' ?_
  filter_upwards with x
  simp only [Function.comp, L]
  rw [log_div (P_pos x).ne' (Q_pos x).ne']

/-- Antiderivatives of 1/(1+t^4) and t^2/(1+t^4). -/
noncomputable def F1 (t : ℝ) : ℝ := A t / (2 * sqrt 2) + L t / (4 * sqrt 2)
noncomputable def F2 (t : ℝ) : ℝ := A t / (2 * sqrt 2) - L t / (4 * sqrt 2)

lemma F1_deriv (x : ℝ) : HasDerivAt F1 (x ^ 0 / (1 + x ^ 4)) x := by
  have h := ((A_deriv x).div_const (2 * sqrt 2)).add ((L_deriv x).div_const (4 * sqrt 2))
  have : (0 : ℝ) < x ^ 4 + 1 := by positivity
  have key : sqrt 2 * (x ^ 2 + 1) / (x ^ 4 + 1) / (2 * sqrt 2) +
      2 * sqrt 2 * (1 - x ^ 2) / (x ^ 4 + 1) / (4 * sqrt 2) = x ^ 0 / (1 + x ^ 4) := by
    have := s2pos; field_simp; ring
  rw [key] at h; exact h

lemma F2_deriv (x : ℝ) : HasDerivAt F2 (x ^ 2 / (1 + x ^ 4)) x := by
  have h := ((A_deriv x).div_const (2 * sqrt 2)).sub ((L_deriv x).div_const (4 * sqrt 2))
  have : (0 : ℝ) < x ^ 4 + 1 := by positivity
  have key : sqrt 2 * (x ^ 2 + 1) / (x ^ 4 + 1) / (2 * sqrt 2) -
      2 * sqrt 2 * (1 - x ^ 2) / (x ^ 4 + 1) / (4 * sqrt 2) = x ^ 2 / (1 + x ^ 4) := by
    have := s2pos; field_simp; ring
  rw [key] at h; exact h

lemma A1 : A 1 = π / 2 := by
  unfold A
  have h : sqrt 2 * 1 - 1 = (sqrt 2 * 1 + 1)⁻¹ := by
    have := s2; have := s2pos
    field_simp; nlinarith
  rw [h, arctan_inv_of_pos (by have := s2pos; linarith)]; ring

lemma L1 : L 1 = 2 * log (1 + sqrt 2) := by
  unfold L
  have hQ := Q_pos 1
  have h : P 1 = (1 + sqrt 2) ^ 2 * Q 1 := by
    unfold P Q; have := s2; nlinarith
  have h1 : (0 : ℝ) < 1 + sqrt 2 := by have := s2pos; linarith
  rw [h, log_mul (by positivity) hQ.ne', log_pow]; push_cast; ring

lemma F1_0 : F1 0 = 0 := by unfold F1; rw [A0, L0]; ring
lemma F2_0 : F2 0 = 0 := by unfold F2; rw [A0, L0]; ring

lemma F1_1 : F1 1 = OMA.S_oeis_a093954_c2.A181048 := by
  unfold F1 OMA.S_oeis_a093954_c2.A181048; rw [A1, L1]; have := s2pos; field_simp; ring

lemma F2_1 : F2 1 = OMA.S_oeis_a093954_c2.A181049 := by
  unfold F2 OMA.S_oeis_a093954_c2.A181049; rw [A1, L1]; have := s2pos; field_simp; ring

lemma F2_lim : Tendsto F2 atTop (𝓝 (π / (2 * sqrt 2))) := by
  have h := (A_lim.div_const (2 * sqrt 2)).sub (L_lim.div_const (4 * sqrt 2))
  rw [zero_div, sub_zero] at h; exact h

lemma int01 (r : ℕ) : ∫ x in (0 : ℝ)..1, x ^ r / (1 + x ^ 4) =
    (if r = 0 then F1 1 - F1 0 else F2 1 - F2 0) + 0 ∨ r ≠ 0 ∧ r ≠ 2 := by
  by_cases h0 : r = 0
  · subst h0; left; simp only [if_true, add_zero]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => F1_deriv x) ?_
    exact (continuous_const.div (by fun_prop) (fun x => by positivity)).intervalIntegrable _ _
  by_cases h2 : r = 2
  · subst h2; left; simp only [if_neg (by norm_num : (2 : ℕ) ≠ 0), add_zero]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => F2_deriv x) ?_
    exact ((continuous_pow 2).div (by fun_prop) (fun x => by positivity)).intervalIntegrable _ _
  right; exact ⟨h0, h2⟩

/-- The partial sums of (-1)^k/(4k+r+1) as an integral over [0,1]. -/
lemma psum_eq (r n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (4 * (k : ℝ) + (r + 1)) =
      ∫ x in (0 : ℝ)..1, x ^ r * (1 - (-x ^ 4) ^ n) / (1 + x ^ 4) := by
  have e1 : ∀ k : ℕ, (-1 : ℝ) ^ k / (4 * (k : ℝ) + (r + 1)) =
      ∫ x in (0 : ℝ)..1, (-1 : ℝ) ^ k * x ^ (4 * k + r) := by
    intro k
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast; simp; ring
  rw [Finset.sum_congr rfl (fun k _ => e1 k), ← intervalIntegral.integral_finsetSum
    (f := fun k (x : ℝ) => (-1 : ℝ) ^ k * x ^ (4 * k + r))
    (fun k _ => (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  have hy : (-x ^ 4) ≠ 1 := by nlinarith [sq_nonneg (x ^ 2)]
  have hd : (1 : ℝ) + x ^ 4 ≠ 0 := by positivity
  have hg := geom_sum_eq hy n
  have : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (4 * k + r) =
      x ^ r * ∑ k ∈ Finset.range n, (-x ^ 4) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show (-x ^ 4) ^ k = (-1) ^ k * (x ^ 4) ^ k from neg_pow _ _, pow_add, pow_mul]; ring
  rw [this, hg]
  have hd' : -x ^ 4 - 1 ≠ 0 := by intro h; apply hd; linarith
  field_simp
  ring

lemma psum_tendsto (r : ℕ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (4 * (k : ℝ) + (r + 1)))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, x ^ r / (1 + x ^ 4))) := by
  have hc : ∀ n : ℕ, Continuous (fun x : ℝ => x ^ r * (1 - (-x ^ 4) ^ n) / (1 + x ^ 4)) :=
    fun n => Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
  have hc0 : Continuous (fun x : ℝ => x ^ r / (1 + x ^ 4)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
  have bound : ∀ n : ℕ, |∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (4 * (k : ℝ) + (r + 1)) -
      ∫ x in (0 : ℝ)..1, x ^ r / (1 + x ^ 4)| ≤ 1 / (4 * (n : ℝ) + 1) := by
    intro n
    rw [psum_eq, ← intervalIntegral.integral_sub ((hc n).intervalIntegrable _ _)
      (hc0.intervalIntegrable _ _)]
    have hi : ∫ x in (0 : ℝ)..1, x ^ (4 * n) = 1 / (4 * (n : ℝ) + 1) := by
      rw [integral_pow]; push_cast; simp
    rw [← hi, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall (fun x hx => ?_)) ((continuous_pow _).intervalIntegrable _ _)
    obtain ⟨h0, h1⟩ := hx
    have hd : (0 : ℝ) < 1 + x ^ 4 := by positivity
    have e : x ^ r * (1 - (-x ^ 4) ^ n) / (1 + x ^ 4) - x ^ r / (1 + x ^ 4) =
        -(x ^ r * (-x ^ 4) ^ n / (1 + x ^ 4)) := by field_simp; ring
    rw [e, norm_neg, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_neg,
      abs_of_pos hd, abs_of_pos h0, abs_pow, abs_of_pos h0, ← pow_mul]
    rw [div_le_iff₀ hd]
    have hxr : x ^ r ≤ 1 := pow_le_one₀ h0.le h1
    have hx4 : 0 ≤ x ^ (4 * n) := by positivity
    have : 0 ≤ x ^ 4 * x ^ (4 * n) := by positivity
    nlinarith
  have hlim : Tendsto (fun n : ℕ => 1 / (4 * (n : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _
      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [Real.norm_eq_abs]; exact bound n

lemma lim1 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (4 * (k : ℝ) + 1))
    atTop (𝓝 OMA.S_oeis_a093954_c2.A181048) := by
  have h := psum_tendsto 0
  have hv : ∫ x in (0 : ℝ)..1, x ^ 0 / (1 + x ^ 4) = OMA.S_oeis_a093954_c2.A181048 := by
    rcases int01 0 with h' | h'
    · rw [h']; simp [F1_0, F1_1]
    · exact absurd rfl h'.1
  rw [hv] at h
  refine h.congr (fun n => Finset.sum_congr rfl (fun k _ => ?_))
  norm_num

lemma lim3 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (4 * (k : ℝ) + 3))
    atTop (𝓝 OMA.S_oeis_a093954_c2.A181049) := by
  have h := psum_tendsto 2
  have hv : ∫ x in (0 : ℝ)..1, x ^ 2 / (1 + x ^ 4) = OMA.S_oeis_a093954_c2.A181049 := by
    rcases int01 2 with h' | h'
    · rw [h']; simp [F2_0, F2_1]
    · exact absurd rfl h'.2
  rw [hv] at h
  refine h.congr (fun n => Finset.sum_congr rfl (fun k _ => ?_))
  norm_num

lemma sum_AB : π / (2 * sqrt 2) = OMA.S_oeis_a093954_c2.A181048 + OMA.S_oeis_a093954_c2.A181049 := by
  unfold OMA.S_oeis_a093954_c2.A181048 OMA.S_oeis_a093954_c2.A181049
  have := s2pos; field_simp; ring

/-- The pair sums. -/
noncomputable def T (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((-1 : ℝ) ^ k / (4 * (k : ℝ) + 1) + (-1 : ℝ) ^ k / (4 * (k : ℝ) + 3))

lemma T_lim : Tendsto T atTop (𝓝 (π / (2 * sqrt 2))) := by
  rw [sum_AB]
  refine (lim1.add lim3).congr (fun n => ?_)
  unfold T; rw [Finset.sum_add_distrib]

lemma S_two (n : ℕ) : OMA.S_oeis_a093954_c2.S (2 * n) = T n := by
  induction n with
  | zero => simp [OMA.S_oeis_a093954_c2.S, T]
  | succ n ih =>
    unfold OMA.S_oeis_a093954_c2.S at *
    unfold T at *
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have e1 : (2 * n) / 2 = n := by omega
    have e2 : (2 * n + 1) / 2 = n := by omega
    rw [e1, e2]; push_cast; ring_nf

lemma S_odd (n : ℕ) : OMA.S_oeis_a093954_c2.S (2 * n + 1) =
    T n + (-1 : ℝ) ^ n / (4 * (n : ℝ) + 1) := by
  rw [← S_two]; unfold OMA.S_oeis_a093954_c2.S
  rw [Finset.sum_range_succ, show (2 * n) / 2 = n by omega]; push_cast; ring_nf

lemma S_lim : Tendsto OMA.S_oeis_a093954_c2.S atTop (𝓝 (π / (2 * sqrt 2))) := by
  have hterm : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / (4 * (n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (4 * (n : ℝ) + 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ _
        (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine h1.congr (fun n => ?_)
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hodd : Tendsto (fun n : ℕ => OMA.S_oeis_a093954_c2.S (2 * n + 1)) atTop
      (𝓝 (π / (2 * sqrt 2))) := by
    have := T_lim.add hterm
    rw [add_zero] at this
    exact this.congr (fun n => (S_odd n).symm)
  have heven : Tendsto (fun n : ℕ => OMA.S_oeis_a093954_c2.S (2 * n)) atTop
      (𝓝 (π / (2 * sqrt 2))) := T_lim.congr (fun n => (S_two n).symm)
  rw [Metric.tendsto_atTop] at *
  intro ε hε
  obtain ⟨N1, hN1⟩ := heven ε hε
  obtain ⟨N2, hN2⟩ := hodd ε hε
  refine ⟨2 * (N1 + N2), fun m hm => ?_⟩
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · exact hN1 q (by omega)
  · exact hN2 q (by omega)

lemma Ico_sum (n : ℕ) :
    ∑ k ∈ Finset.Ico (-(n : ℤ)) n, (-1 : ℝ) ^ k / (4 * (k : ℝ) + 1) = T n := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    have hs : Finset.Ico (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n : ℤ) + 1)) (insert (n : ℤ) (Finset.Ico (-(n : ℤ)) n)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    unfold T; rw [Finset.sum_range_succ]
    have e1 : (-1 : ℝ) ^ (-((n : ℤ) + 1)) = -(-1 : ℝ) ^ n := by
      rw [zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_succ]
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num
    have e2 : (-1 : ℝ) ^ (n : ℤ) = (-1 : ℝ) ^ n := zpow_natCast _ _
    rw [e1, e2]
    have h3 : (4 * (((-((n : ℤ) + 1)) : ℤ) : ℝ) + 1) = -(4 * (n : ℝ) + 3) := by push_cast; ring
    have h4 : (4 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h5 : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
    rw [h3]; push_cast
    rw [div_neg, neg_div, neg_neg]; ring

lemma pair_sum (n : ℕ) : 2 * ∑ k ∈ Finset.range n,
    (-1 : ℝ) ^ k * (4 * (k : ℝ) + 2) / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3)) = T n := by
  unfold T; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h4 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h5 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
  field_simp; ring

/-- An antiderivative of sqrt(tan x) on [0, Pi/2), continued at Pi/2 by its limit. -/
noncomputable def G (x : ℝ) : ℝ := if x < π / 2 then 2 * F2 (sqrt (tan x)) else 2 * (π / (2 * sqrt 2))

lemma F2_cont : Continuous F2 := continuous_iff_continuousAt.2 (fun t => (F2_deriv t).continuousAt)

lemma cos_pos' {x : ℝ} (h0 : 0 ≤ x) (h1 : x < π / 2) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩

lemma G_eq {x : ℝ} (h : x < π / 2) : G x = 2 * F2 (sqrt (tan x)) := if_pos h

lemma G_cont : ContinuousOn G (Set.Icc 0 (π / 2)) := by
  intro x hx
  rcases lt_or_eq_of_le hx.2 with h | h
  · refine ContinuousAt.continuousWithinAt ?_
    have hev : (fun y => 2 * F2 (sqrt (tan y))) =ᶠ[𝓝 x] G := by
      filter_upwards [Iio_mem_nhds h] with y hy using (G_eq hy).symm
    refine ContinuousAt.congr ?_ hev
    have ht : ContinuousAt tan x := continuousAt_tan.2 (cos_pos' hx.1 h).ne'
    exact (continuous_const.mul F2_cont).continuousAt.comp
      (continuous_sqrt.continuousAt.comp ht)
  · subst h
    refine ContinuousWithinAt.mono ?_ Set.Icc_subset_Iic_self
    refine continuousWithinAt_Iio_iff_Iic.1 ?_
    unfold ContinuousWithinAt
    rw [show G (π / 2) = 2 * (π / (2 * sqrt 2)) from if_neg (lt_irrefl _)]
    have hl := (F2_lim.comp (tendsto_sqrt_atTop.comp tendsto_tan_pi_div_two)).const_mul 2
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (G_eq hy).symm

lemma G_deriv {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : HasDerivAt G (sqrt (tan x)) x := by
  have hc := cos_pos' hx.1.le hx.2
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [pi_pos, hx.2])
  have htp : 0 < tan x := by rw [tan_eq_sin_div_cos]; positivity
  have h1 := hasDerivAt_tan hc.ne'
  have h2 := h1.sqrt htp.ne'
  have h3 := ((F2_deriv (sqrt (tan x))).comp x h2).const_mul 2
  have hev : (fun y => 2 * F2 (sqrt (tan y))) =ᶠ[𝓝 x] G := by
    filter_upwards [Iio_mem_nhds hx.2] with y hy using (G_eq hy).symm
  refine (h3.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hsq : sqrt (tan x) ^ 2 = tan x := sq_sqrt htp.le
  have hsq4 : sqrt (tan x) ^ 4 = tan x ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hsq]
  have hcos : cos x ^ 2 = (1 + tan x ^ 2)⁻¹ := (inv_one_add_tan_sq hc.ne').symm
  have hsp : 0 < sqrt (tan x) := sqrt_pos.2 htp
  rw [hsq, hsq4, hcos]
  have hd : (0 : ℝ) < 1 + tan x ^ 2 := by positivity
  field_simp
  exact hsq.symm

lemma sqrt_tan_int : ∫ x in (0 : ℝ)..(π / 2), sqrt (tan x) = 2 * (π / (2 * sqrt 2)) := by
  have hpi : (0 : ℝ) ≤ π / 2 := by linarith [pi_pos]
  have hint : IntervalIntegrable (fun x => sqrt (tan x)) MeasureTheory.volume 0 (π / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
    exact intervalIntegral.integrableOn_deriv_of_nonneg G_cont (fun x hx => G_deriv hx)
      (fun x _ => sqrt_nonneg _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi G_cont (fun x hx => G_deriv hx) hint,
    show G (π / 2) = 2 * (π / (2 * sqrt 2)) from if_neg (lt_irrefl _),
    G_eq (by linarith [pi_pos]), tan_zero, sqrt_zero, F2_0]
  ring

end A093954Int

theorem OMA.solution : type_of% @OMA.S_oeis_a093954_c2.main := by
  refine ⟨A093954Old.parent_sol, A093954Int.S_lim, ?_, ?_,
    ⟨A093954Int.sum_AB, A093954Int.lim1, A093954Int.lim3⟩, ?_⟩
  · exact A093954Int.T_lim.congr (fun n => (A093954Int.Ico_sum n).symm)
  · exact A093954Int.T_lim.congr (fun n => (A093954Int.pair_sum n).symm)
  · rw [A093954Int.sqrt_tan_int]; ring
