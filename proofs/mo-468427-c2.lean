import OMAStatements.S_mo_468427_c2

/-!
Proof of `OMA.S_mo_468427_c2.main`:
1. Verbatim parent identity `zeta(s) * zeta(s - 1) = sum sigma_1(m) / m^s` for `2 < s.re`.
2. General Dirichlet generating function `prod_{j < n} zeta(s - j) = sum f_n(m) / m^s` for
   `n < s.re`, proved by induction on `n` via `LSeriesHasSum.convolution`.
3. Error-term transfer from `sigma_1` to `f_n` (`n >= 3`) following Ofir Gorodetsky's method:
   write `f_n = f_{n-2} * g_n` where `g_n(m) = m^{n-2} * sigma_1(m)`, apply discrete Abel
   summation to `G_n(y) = sum_{q <= y} g_n(q)`, and sum against `f_{n-2}(d)` using absolute
   convergence of `sum_{d >= 1} f_{n-2}(d) / d^{n-1} = prod_{l = 2}^{n-1} zeta(l)`.
4. Sharpness barrier (`n >= 2`): `f_n(p) = sum_{j < n} p^j` on primes `p` contradicts any
   `o(x^{n-1})` error term because `prod_{l = 2}^{n} zeta(l) > 1`.

Credit: @pankajarm (corrected edition and full proof); preserves and generalizes the Dirichlet
convolution proof of `mo-468427` by @zarnab222-dev (PR #175840).
-/

noncomputable section

namespace OMA.Mo468427C2

open OMA.S_mo_468427_c2

/-! ### Section 1: Dirichlet generating function for `sublatticeCount n` -/

private lemma pow_LSeriesHasSum (k : ℕ) (s : ℂ) (hs : (k : ℝ) + 1 < s.re) :
    LSeriesHasSum (fun m : ℕ => (((ArithmeticFunction.pow k : ArithmeticFunction ℕ) m : ℕ) : ℂ)) s
      (riemannZeta (s - (k : ℂ))) := by
  have hs' : 1 < (s - (k : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have h := LSeriesHasSum_one (s := s - (k : ℂ)) hs'
  unfold LSeriesHasSum at h ⊢
  convert h using 1
  funext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm]
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simp only [ArithmeticFunction.pow_apply, hm, and_false, if_false, Pi.one_apply, Nat.cast_pow]
    rw [Complex.cpow_sub _ _ hm', Complex.cpow_natCast]
    field_simp

private lemma sublatticeCount_LSeriesHasSum (n : ℕ) : ∀ s : ℂ, (n : ℝ) < s.re →
    LSeriesHasSum (fun m : ℕ => ((sublatticeCount n m : ℕ) : ℂ)) s
      (∏ j ∈ Finset.range n, riemannZeta (s - (j : ℂ))) := by
  induction n with
  | zero =>
    intro s _
    unfold LSeriesHasSum
    simp only [Finset.range_zero, Finset.prod_empty]
    have hterm : LSeries.term (fun m => ((sublatticeCount 0 m : ℕ) : ℂ)) s =
        fun m : ℕ => if m = 1 then (1 : ℂ) else 0 := by
      funext m
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [LSeries.term_of_ne_zero hm]
        change (((1 : ArithmeticFunction ℕ) m : ℕ) : ℂ) / (m : ℂ) ^ s = if m = 1 then 1 else 0
        rw [ArithmeticFunction.one_apply]
        split_ifs with h1
        · subst h1; simp
        · simp
    rw [hterm]
    exact hasSum_ite_eq 1 (1 : ℂ)
  | succ k ih =>
    intro s hs
    have hsk : (k : ℝ) < s.re := by
      have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      linarith
    have hs1 : (k : ℝ) + 1 < s.re := by
      push_cast at hs; exact hs
    have hc := (ih s hsk).convolution (pow_LSeriesHasSum k s hs1)
    have hconv : LSeries.convolution
        (fun m : ℕ => ((sublatticeCount k m : ℕ) : ℂ))
        (fun m : ℕ => (((ArithmeticFunction.pow k : ArithmeticFunction ℕ) m : ℕ) : ℂ)) =
        fun m : ℕ => ((sublatticeCount (k + 1) m : ℕ) : ℂ) := by
      rw [LSeries.convolution_def]
      funext m
      change ∑ x ∈ m.divisorsAntidiagonal,
          ((sublatticeCount k x.1 : ℕ) : ℂ) *
            (((ArithmeticFunction.pow k : ArithmeticFunction ℕ) x.2 : ℕ) : ℂ) =
        (((sublatticeCount k * ArithmeticFunction.pow k) m : ℕ) : ℂ)
      rw [ArithmeticFunction.mul_apply]
      push_cast
      rfl
    rw [hconv, ← Finset.prod_range_succ] at hc
    exact hc

private lemma sublatticeCount_two : sublatticeCount 2 = ArithmeticFunction.sigma 1 := by
  ext m
  change (1 * ArithmeticFunction.pow 0 * ArithmeticFunction.pow 1) m =
    ArithmeticFunction.sigma 1 m
  rw [one_mul]
  have hpow0 : (ArithmeticFunction.pow 0 : ArithmeticFunction ℕ) = ArithmeticFunction.zeta := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [ArithmeticFunction.pow_apply, hk]
  rw [hpow0, ArithmeticFunction.zeta_mul_pow_eq_sigma]

private lemma part2 : ∀ n : ℕ, ∀ s : ℂ, (n : ℝ) < s.re →
    (∏ j ∈ Finset.range n, riemannZeta (s - (j : ℂ))) =
      ∑' m : ℕ, ((sublatticeCount n m : ℕ) : ℂ) / (m : ℂ) ^ s := by
  intro n s hs
  have hc := sublatticeCount_LSeriesHasSum n s hs
  rw [← hc.tsum_eq]
  refine tsum_congr fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [LSeries.term_of_ne_zero hm]

private lemma part1 : ∀ s : ℂ, 2 < s.re →
    riemannZeta s * riemannZeta (s - 1) =
      ∑' m : ℕ, ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) / (m : ℂ) ^ s := by
  intro s hs
  have h2 := part2 2 s (by exact_mod_cast hs)
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h2
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one] at h2
  rw [h2, sublatticeCount_two]

/-! ### Section 2: Real zeta values and real Dirichlet series of `sublatticeCount` -/

private lemma riemannZeta_nat_eq_ofReal {l : ℕ} (hl : 2 ≤ l) :
    riemannZeta (l : ℂ) = ((∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ l : ℝ) : ℂ) := by
  have hl' : 1 < (l : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < l)
  rw [zeta_eq_tsum_one_div_nat_cpow hl', Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [Complex.cpow_natCast]
  push_cast
  rfl

private lemma riemannZeta_nat_im {l : ℕ} (hl : 2 ≤ l) : (riemannZeta (l : ℂ)).im = 0 := by
  rw [riemannZeta_nat_eq_ofReal hl, Complex.ofReal_im]

private lemma riemannZeta_nat_re_gt_one {l : ℕ} (hl : 2 ≤ l) : 1 < (riemannZeta (l : ℂ)).re := by
  rw [riemannZeta_nat_eq_ofReal hl, Complex.ofReal_re]
  have hsum : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ l) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hle := hsum.sum_le_tsum ({1, 2} : Finset ℕ) (fun m _ => by positivity)
  have h12 : ∑ m ∈ ({1, 2} : Finset ℕ), (1 : ℝ) / (m : ℝ) ^ l = 1 + 1 / (2 : ℝ) ^ l := by
    rw [Finset.sum_pair (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ l := by positivity
  linarith

private lemma riemannZeta_two_re : (riemannZeta (2 : ℂ)).re = Real.pi ^ 2 / 6 := by
  rw [riemannZeta_two]
  have h : ((Real.pi : ℂ) ^ 2 / 6) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.ofReal_re]

private lemma prod_re_of_im_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (him : ∀ i ∈ s, (f i).im = 0) :
    (∏ i ∈ s, f i).re = ∏ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_im : (f a).im = 0 := him a (Finset.mem_insert_self a t)
    have ht_im : ∀ i ∈ t, (f i).im = 0 := fun i hi => him i (Finset.mem_insert_of_mem hi)
    have hprod_im : (∏ i ∈ t, f i).im = 0 := by
      have hreal : ∀ i ∈ t, f i = ((f i).re : ℂ) := fun i hi =>
        Complex.ext rfl (by simp [ht_im i hi])
      rw [Finset.prod_congr rfl hreal, ← Complex.ofReal_prod, Complex.ofReal_im]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.mul_re, ha_im, hprod_im,
      mul_zero, sub_zero, ih ht_im]

private lemma sublatticeCount_real_hasSum {r a : ℕ} (hra : r + 1 ≤ a) :
    HasSum (fun d : ℕ => (sublatticeCount r d : ℝ) / (d : ℝ) ^ a)
      (∏ l ∈ Finset.Icc (a - r + 1) a, (riemannZeta (l : ℂ)).re) := by
  have ha_gt : (r : ℝ) < ((a : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : r < a)
  have hc := sublatticeCount_LSeriesHasSum r (a : ℂ) ha_gt
  have hre := Complex.reCLM.hasSum hc
  have hfun : (fun d : ℕ => Complex.reCLM (LSeries.term (fun m => ((sublatticeCount r m : ℕ) : ℂ)) (a : ℂ) d)) =
      fun d : ℕ => (sublatticeCount r d : ℝ) / (d : ℝ) ^ a := by
    funext d
    rcases eq_or_ne d 0 with rfl | hd
    · simp [zero_pow (by omega : a ≠ 0)]
    · rw [LSeries.term_of_ne_zero hd]
      have hcast : ((sublatticeCount r d : ℕ) : ℂ) / (d : ℂ) ^ (a : ℂ) =
          (((sublatticeCount r d : ℝ) / (d : ℝ) ^ a : ℝ) : ℂ) := by
        rw [Complex.cpow_natCast]
        push_cast
        rfl
      rw [hcast]
      exact Complex.ofReal_re _
  rw [hfun] at hre
  have hprod_re : Complex.reCLM (∏ j ∈ Finset.range r, riemannZeta ((a : ℂ) - (j : ℂ))) =
      ∏ l ∈ Finset.Icc (a - r + 1) a, (riemannZeta (l : ℂ)).re := by
    change (∏ j ∈ Finset.range r, riemannZeta ((a : ℂ) - (j : ℂ))).re = _
    rw [prod_re_of_im_zero]
    · refine Finset.prod_bij (fun j _ => a - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_range] at hj₁ hj₂
        omega
      · intro l hl
        rw [Finset.mem_Icc] at hl
        exact ⟨a - l, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        have hsub : (a : ℂ) - (j : ℂ) = ((a - j : ℕ) : ℂ) := by
          rw [Nat.cast_sub (by omega)]
        rw [hsub]
    · intro j hj
      rw [Finset.mem_range] at hj
      have hsub : (a : ℂ) - (j : ℂ) = ((a - j : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub]
      exact riemannZeta_nat_im (by omega)
  rwa [hprod_re] at hre

/-! ### Section 3: Convolution factorization and Abel summation for `part3` -/

private def weightedSigma (k : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun m => m ^ k * ArithmeticFunction.sigma 1 m, by simp⟩

private lemma sublatticeCount_eq_mul_weightedSigma (k : ℕ) :
    sublatticeCount (k + 2) = sublatticeCount k * weightedSigma k := by
  change sublatticeCount k * ArithmeticFunction.pow k * ArithmeticFunction.pow (k + 1) =
    sublatticeCount k * weightedSigma k
  rw [mul_assoc]
  congr 1
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [weightedSigma]
  · rw [ArithmeticFunction.mul_apply]
    change ∑ x ∈ m.divisorsAntidiagonal,
        ((ArithmeticFunction.pow k : ArithmeticFunction ℕ) x.1) *
          ((ArithmeticFunction.pow (k + 1) : ArithmeticFunction ℕ) x.2) =
      m ^ k * ArithmeticFunction.sigma 1 m
    have hsum : ∑ x ∈ m.divisorsAntidiagonal,
        ((ArithmeticFunction.pow k : ArithmeticFunction ℕ) x.1) *
          ((ArithmeticFunction.pow (k + 1) : ArithmeticFunction ℕ) x.2) =
        ∑ x ∈ m.divisorsAntidiagonal, m ^ k * x.2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have hx1 : x.1 ≠ 0 := by intro h; rw [h, zero_mul] at hx; exact hm hx.1.symm
      have hx2 : x.2 ≠ 0 := by intro h; rw [h, mul_zero] at hx; exact hm hx.1.symm
      simp only [ArithmeticFunction.pow_apply, hx1, hx2, and_false, if_false]
      calc x.1 ^ k * x.2 ^ (k + 1) = (x.1 * x.2) ^ k * x.2 := by rw [mul_pow, pow_succ]; ring
        _ = m ^ k * x.2 := by rw [hx.1]
    rw [hsum, ← Finset.mul_sum, ArithmeticFunction.sigma_apply]
    congr 1
    rw [Nat.sum_divisorsAntidiagonal (f := fun _ b => b)]
    simp only [pow_one]
    have hbij : ∑ d ∈ m.divisors, m / d = ∑ d ∈ m.divisors, d := by
      refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
      · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
        have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
        have hdiv_ne : m / d₁ ≠ 0 := by
          intro h0; rw [h0, mul_zero] at h1; exact hm h1.symm
        have hmul : d₁ * (m / d₁) = d₂ * (m / d₁) := by rw [h1, heq, h2]
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hdiv_ne) hmul
      · intro d hd
        exact ⟨m / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm⟩,
          Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm⟩
      · intro d _; rfl
    exact hbij

private lemma sum_Icc_mul_arithmeticFunction (f g : ArithmeticFunction ℕ) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ((f * g) m : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (f d : ℝ) * ∑ q ∈ Finset.Icc 1 (N / d), (g q : ℝ) := by
  have hnat : ∑ m ∈ Finset.Icc 1 N, (f * g) m =
      ∑ d ∈ Finset.Icc 1 N, f d * ∑ q ∈ Finset.Icc 1 (N / d), g q := by
    simp_rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2.1, x.2.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma] at hx ⊢
      rw [Finset.mem_Icc] at hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have hm_pos : 1 ≤ x.1 := hx.1.1
      have ha_pos : 1 ≤ x.2.1 := by
        by_contra h; push Not at h
        have h0 : x.2.1 = 0 := by omega
        rw [h0, zero_mul] at hx; omega
      have hb_pos : 1 ≤ x.2.2 := by
        by_contra h; push Not at h
        have h0 : x.2.2 = 0 := by omega
        rw [h0, mul_zero] at hx; omega
      have ha_le : x.2.1 ≤ N := by
        calc x.2.1 = x.2.1 * 1 := (mul_one _).symm
          _ ≤ x.2.1 * x.2.2 := Nat.mul_le_mul_left _ hb_pos
          _ = x.1 := hx.2.1
          _ ≤ N := hx.1.2
      have hb_le : x.2.2 ≤ N / x.2.1 :=
        (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm, hx.2.1]; exact hx.1.2)
      exact ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩
    · intro x hx y hy heq
      rw [Finset.mem_sigma] at hx hy
      rw [Nat.mem_divisorsAntidiagonal] at hx hy
      have h1 : x.2.1 = y.2.1 := congrArg Sigma.fst heq
      have h2 : x.2.2 = y.2.2 := by
        have := congrArg Sigma.snd heq
        simpa using this
      have hm : x.1 = y.1 := by rw [← hx.2.1, ← hy.2.1, h1, h2]
      cases x with
      | mk xm xp =>
        cases y with
        | mk ym yp =>
          cases xp with
          | mk xa xb =>
            cases yp with
            | mk ya yb =>
              dsimp only at hm h1 h2
              subst hm; subst h1; subst h2; rfl
    · intro y hy
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hy
      have hd_pos : 1 ≤ y.1 := hy.1.1
      have hq_pos : 1 ≤ y.2 := hy.2.1
      have hmul_le : y.1 * y.2 ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hy.2.2
      have hmul_pos : 1 ≤ y.1 * y.2 := Nat.mul_pos hd_pos hq_pos
      refine ⟨⟨y.1 * y.2, (y.1, y.2)⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨hmul_pos, hmul_le⟩, rfl, Nat.pos_iff_ne_zero.mp hmul_pos⟩
    · intro x _; rfl
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
  simpa only [Nat.cast_sum, Nat.cast_mul] using hcast

private lemma abel_sum_Icc (k : ℕ) (S : ℕ → ℝ) (hS0 : S 0 = 0) :
    ∀ M : ℕ, 1 ≤ M →
      ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k * (S q - S (q - 1)) =
        (M : ℝ) ^ k * S M -
          ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * S q := by
  intro M hM
  induction M with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hS0]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hstep : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hstep2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem2 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      rw [hstep, Finset.sum_insert hnotmem, ih hm1]
      simp only [Nat.add_sub_cancel]
      rw [hstep2, Finset.sum_insert hnotmem2]
      ring

private lemma pow_sum_bounds (r M : ℕ) :
    (M : ℝ) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) ≤ ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ r ∧
      ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ r ≤
        (M : ℝ) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) + (M : ℝ) ^ r := by
  have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hdiff_step : ∀ q : ℕ, 1 ≤ q →
      ((r + 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) ^ r ≤
        (q : ℝ) ^ (r + 1) - ((q - 1 : ℕ) : ℝ) ^ (r + 1) ∧
      (q : ℝ) ^ (r + 1) - ((q - 1 : ℕ) : ℝ) ^ (r + 1) ≤
        ((r + 1 : ℕ) : ℝ) * (q : ℝ) ^ r := by
    intro q hq
    have hq_sub : (q : ℝ) - ((q - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hq, Nat.cast_one]; ring
    have hgeom : (q : ℝ) ^ (r + 1) - ((q - 1 : ℕ) : ℝ) ^ (r + 1) =
        ∑ j ∈ Finset.range (r + 1), (q : ℝ) ^ j * ((q - 1 : ℕ) : ℝ) ^ (r - j) := by
      have h := geom_sum₂_mul (q : ℝ) ((q - 1 : ℕ) : ℝ) (r + 1)
      rw [hq_sub, mul_one] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have : r + 1 - 1 - j = r - j := by omega
      rw [this]
    have hle_q : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    have hnn_q1 : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hgeom]
    constructor
    · calc ((r + 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) ^ r
          = ∑ _j ∈ Finset.range (r + 1), ((q - 1 : ℕ) : ℝ) ^ r := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (r + 1), (q : ℝ) ^ j * ((q - 1 : ℕ) : ℝ) ^ (r - j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_range] at hj
            calc ((q - 1 : ℕ) : ℝ) ^ r
                = ((q - 1 : ℕ) : ℝ) ^ j * ((q - 1 : ℕ) : ℝ) ^ (r - j) := by
                    rw [← pow_add, Nat.add_sub_of_le (by omega)]
              _ ≤ (q : ℝ) ^ j * ((q - 1 : ℕ) : ℝ) ^ (r - j) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn_q1 hle_q j) (pow_nonneg hnn_q1 _)
    · calc ∑ j ∈ Finset.range (r + 1), (q : ℝ) ^ j * ((q - 1 : ℕ) : ℝ) ^ (r - j)
          ≤ ∑ _j ∈ Finset.range (r + 1), (q : ℝ) ^ r := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_range] at hj
            calc (q : ℝ) ^ j * ((q - 1 : ℕ) : ℝ) ^ (r - j)
                ≤ (q : ℝ) ^ j * (q : ℝ) ^ (r - j) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn_q1 hle_q _) (pow_nonneg (Nat.cast_nonneg _) _)
              _ = (q : ℝ) ^ r := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        _ = ((r + 1 : ℕ) : ℝ) * (q : ℝ) ^ r := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htele : ∑ q ∈ Finset.Icc 1 M, ((q : ℝ) ^ (r + 1) - ((q - 1 : ℕ) : ℝ) ^ (r + 1)) =
      (M : ℝ) ^ (r + 1) := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hstep : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hstep, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  constructor
  · rw [div_le_iff₀ hr_pos, ← htele, mul_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq => (hdiff_step q (Finset.mem_Icc.mp hq).1).2
  · have hshift : ∀ M' : ℕ, ∑ q ∈ Finset.Icc 1 M', ((q - 1 : ℕ) : ℝ) ^ r + (M' : ℝ) ^ r ≥
        ∑ q ∈ Finset.Icc 1 M', (q : ℝ) ^ r := by
      intro M'
      induction M' with
      | zero => simp
      | succ m ih =>
        have hstep : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hstep, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Nat.add_sub_cancel]
        linarith
    have hshiftM := hshift M
    have hlow : ((r + 1 : ℕ) : ℝ) * ∑ q ∈ Finset.Icc 1 M, ((q - 1 : ℕ) : ℝ) ^ r ≤
        (M : ℝ) ^ (r + 1) := by
      rw [← htele, Finset.mul_sum]
      exact Finset.sum_le_sum fun q hq => (hdiff_step q (Finset.mem_Icc.mp hq).1).1
    have hdiv : ∑ q ∈ Finset.Icc 1 M, ((q - 1 : ℕ) : ℝ) ^ r ≤
        (M : ℝ) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) := (le_div_iff₀ hr_pos).mpr (by linarith)
    linarith

private lemma weightedSigma_sum_bound {k : ℕ} (hk : 1 ≤ k) {φ : ℝ → ℝ}
    (hφ_mono : MonotoneOn φ (Set.Ici 1)) (hφ_ge1 : ∀ x : ℝ, 1 ≤ x → 1 ≤ φ x)
    {C₀ : ℝ} (hC₀ : ∀ x : ℝ, 1 ≤ x →
      |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 m : ℝ)) -
        (Real.pi ^ 2 / 12) * x ^ 2| ≤ C₀ * x * φ x) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ y : ℝ, 1 ≤ y →
      |(∑ q ∈ Finset.Icc 1 ⌊y⌋₊, (weightedSigma k q : ℝ)) -
        (Real.pi ^ 2 / (6 * ((k + 2 : ℕ) : ℝ))) * y ^ (k + 2)| ≤
        C₂ * y ^ (k + 1) * φ y := by
  let C₀' : ℝ := max C₀ 0
  have hC₀'_nn : 0 ≤ C₀' := le_max_right C₀ 0
  have hC₀' : ∀ x : ℝ, 1 ≤ x →
      |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 m : ℝ)) -
        (Real.pi ^ 2 / 12) * x ^ 2| ≤ C₀' * x * φ x := by
    intro x hx
    have h1 := hC₀ x hx
    have hφx : 0 ≤ φ x := by linarith [hφ_ge1 x hx]
    have hle : C₀ * x * φ x ≤ C₀' * x * φ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by linarith)) hφx
    exact le_trans h1 hle
  let C₂ : ℝ := 2 * C₀' + Real.pi ^ 2 / 4
  have hC₂_nn : 0 ≤ C₂ := by positivity
  refine ⟨C₂, hC₂_nn, fun y hy => ?_⟩
  let M : ℕ := ⌊y⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hy)
  have hM_le : (M : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
  let S : ℕ → ℝ := fun m => ∑ j ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 j : ℝ)
  let Mmain : ℕ → ℝ := fun m => (Real.pi ^ 2 / 12) * (m : ℝ) ^ 2
  let E : ℕ → ℝ := fun m => S m - Mmain m
  have hS_diff : ∀ q : ℕ, 1 ≤ q → S q - S (q - 1) = (ArithmeticFunction.sigma 1 q : ℝ) := by
    intro q hq
    dsimp only [S]
    have hsplit : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    ring
  have hMmain_diff : ∀ q : ℕ, 1 ≤ q →
      Mmain q - Mmain (q - 1) = (Real.pi ^ 2 / 12) * (2 * (q : ℝ) - 1) := by
    intro q hq
    dsimp only [Mmain]
    rw [Nat.cast_sub hq, Nat.cast_one]
    ring
  have hG_eq : ∑ q ∈ Finset.Icc 1 M, (weightedSigma k q : ℝ) =
      (∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k * (Mmain q - Mmain (q - 1))) +
        ((M : ℝ) ^ k * E M -
          ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q) := by
    have h1 : ∑ q ∈ Finset.Icc 1 M, (weightedSigma k q : ℝ) =
        ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k * (S q - S (q - 1)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hS_diff q (Finset.mem_Icc.mp hq).1]
      simp [weightedSigma]
    rw [h1, abel_sum_Icc k S (by simp [S]) M hM1, abel_sum_Icc k Mmain (by simp [Mmain]) M hM1]
    have hsub_sum : ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * S q -
        ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * Mmain q =
        ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by dsimp only [E]; ring
    dsimp only [E] at hsub_sum ⊢
    linarith
  have hmain_bound : |(∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k * (Mmain q - Mmain (q - 1))) -
      (Real.pi ^ 2 / (6 * ((k + 2 : ℕ) : ℝ))) * y ^ (k + 2)| ≤
      Real.pi ^ 2 / 4 * y ^ (k + 1) := by
    have hrew : ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k * (Mmain q - Mmain (q - 1)) =
        (Real.pi ^ 2 / 6) * (∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ (k + 1)) -
          (Real.pi ^ 2 / 12) * (∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k) := by
      have hterm : ∀ q ∈ Finset.Icc 1 M,
          (q : ℝ) ^ k * (Mmain q - Mmain (q - 1)) =
            (Real.pi ^ 2 / 6) * (q : ℝ) ^ (k + 1) - (Real.pi ^ 2 / 12) * (q : ℝ) ^ k := by
        intro q hq
        rw [hMmain_diff q (Finset.mem_Icc.mp hq).1, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrew]
    obtain ⟨hpb_lo, hpb_hi⟩ := pow_sum_bounds (k + 1) M
    have hsum_k_le : ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k ≤ (M : ℝ) ^ (k + 1) := by
      calc ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k
          ≤ ∑ _q ∈ Finset.Icc 1 M, (M : ℝ) ^ k := by
            refine Finset.sum_le_sum fun q hq => ?_
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_Icc.mp hq).2) k
        _ = (M : ℝ) ^ (k + 1) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, pow_succ']
    have hsum_k_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
    have hyM_pow : y ^ (k + 2) - (M : ℝ) ^ (k + 2) ≤ ((k + 2 : ℕ) : ℝ) * y ^ (k + 1) := by
      have hgeom : y ^ (k + 2) - (M : ℝ) ^ (k + 2) =
          (y - (M : ℝ)) * ∑ j ∈ Finset.range (k + 2), y ^ j * (M : ℝ) ^ (k + 1 - j) := by
        have h := geom_sum₂_mul y (M : ℝ) (k + 2)
        rw [mul_comm] at h
        exact h.symm
      rw [hgeom]
      have hsum_le : ∑ j ∈ Finset.range (k + 2), y ^ j * (M : ℝ) ^ (k + 1 - j) ≤
          ((k + 2 : ℕ) : ℝ) * y ^ (k + 1) := by
        calc ∑ j ∈ Finset.range (k + 2), y ^ j * (M : ℝ) ^ (k + 1 - j)
            ≤ ∑ _j ∈ Finset.range (k + 2), y ^ (k + 1) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_range] at hj
              calc y ^ j * (M : ℝ) ^ (k + 1 - j)
                  ≤ y ^ j * y ^ (k + 1 - j) :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _)
                      (pow_nonneg (by linarith) _)
                _ = y ^ (k + 1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          _ = ((k + 2 : ℕ) : ℝ) * y ^ (k + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hdiff_nn : 0 ≤ y - (M : ℝ) := by linarith
      have hdiff_le1 : y - (M : ℝ) ≤ 1 := by linarith
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 2), y ^ j * (M : ℝ) ^ (k + 1 - j) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Nat.cast_nonneg _) _)
      calc (y - (M : ℝ)) * ∑ j ∈ Finset.range (k + 2), y ^ j * (M : ℝ) ^ (k + 1 - j)
          ≤ 1 * ∑ j ∈ Finset.range (k + 2), y ^ j * (M : ℝ) ^ (k + 1 - j) :=
            mul_le_mul_of_nonneg_right hdiff_le1 hsum_nn
        _ = ∑ j ∈ Finset.range (k + 2), y ^ j * (M : ℝ) ^ (k + 1 - j) := one_mul _
        _ ≤ ((k + 2 : ℕ) : ℝ) * y ^ (k + 1) := hsum_le
    have hyM_nn : 0 ≤ y ^ (k + 2) - (M : ℝ) ^ (k + 2) :=
      sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _)
    have hMpow_le : (M : ℝ) ^ (k + 1) ≤ y ^ (k + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _
    have hpi2_nn : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
    have hpi6_nn : 0 ≤ Real.pi ^ 2 / 6 := by positivity
    have hpi12_nn : 0 ≤ Real.pi ^ 2 / 12 := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hrew2 : (Real.pi ^ 2 / (6 * ((k + 2 : ℕ) : ℝ))) * y ^ (k + 2) =
        (Real.pi ^ 2 / 6) * (y ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) := by ring
    rw [hrew2, abs_le]
    have hdiv_hyM : (y ^ (k + 2) - (M : ℝ) ^ (k + 2)) / ((k + 2 : ℕ) : ℝ) ≤ y ^ (k + 1) := by
      rw [div_le_iff₀ hk2_pos]
      linarith
    have hdiv_nn : 0 ≤ (y ^ (k + 2) - (M : ℝ) ^ (k + 2)) / ((k + 2 : ℕ) : ℝ) :=
      div_nonneg hyM_nn hk2_pos.le
    have hpi_pb_lo : (Real.pi ^ 2 / 6) * ((M : ℝ) ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) ≤
        (Real.pi ^ 2 / 6) * ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hpb_lo hpi6_nn
    have hpi_pb_hi : (Real.pi ^ 2 / 6) * ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ (k + 1) ≤
        (Real.pi ^ 2 / 6) * ((M : ℝ) ^ (k + 2) / ((k + 2 : ℕ) : ℝ) + (M : ℝ) ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left hpb_hi hpi6_nn
    have hpi_sk_le : (Real.pi ^ 2 / 12) * ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k ≤
        (Real.pi ^ 2 / 12) * y ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (le_trans hsum_k_le hMpow_le) hpi12_nn
    have hpi_sk_nn : 0 ≤ (Real.pi ^ 2 / 12) * ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k :=
      mul_nonneg hpi12_nn hsum_k_nn
    have hpi_div_le : (Real.pi ^ 2 / 6) * ((y ^ (k + 2) - (M : ℝ) ^ (k + 2)) / ((k + 2 : ℕ) : ℝ)) ≤
        (Real.pi ^ 2 / 6) * y ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hdiv_hyM hpi6_nn
    have hpi_div_nn : 0 ≤ (Real.pi ^ 2 / 6) * ((y ^ (k + 2) - (M : ℝ) ^ (k + 2)) / ((k + 2 : ℕ) : ℝ)) :=
      mul_nonneg hpi6_nn hdiv_nn
    have hpi_Mpow : (Real.pi ^ 2 / 6) * (M : ℝ) ^ (k + 1) ≤ (Real.pi ^ 2 / 6) * y ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hMpow_le hpi6_nn
    have hpi_y_nn : 0 ≤ Real.pi ^ 2 * y ^ (k + 1) :=
      mul_nonneg hpi2_nn (pow_nonneg (by linarith) _)
    have hsplit_div : (Real.pi ^ 2 / 6) * ((M : ℝ) ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) -
        (Real.pi ^ 2 / 6) * (y ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) =
        -((Real.pi ^ 2 / 6) * ((y ^ (k + 2) - (M : ℝ) ^ (k + 2)) / ((k + 2 : ℕ) : ℝ))) := by ring
    constructor
    · linarith
    · linarith
  have herr_bound : |(M : ℝ) ^ k * E M -
      ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q| ≤
      2 * C₀' * y ^ (k + 1) * φ y := by
    have hE_le : ∀ m : ℕ, 1 ≤ m → m ≤ M → |E m| ≤ C₀' * y * φ y := by
      intro m hm1 hmM
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_le_y : (m : ℝ) ≤ y := le_trans (by exact_mod_cast hmM) hM_le
      have hEm := hC₀' (m : ℝ) hm_ge1
      rw [Nat.floor_natCast] at hEm
      have hφ_le : φ (m : ℝ) ≤ φ y := hφ_mono hm_ge1 hy hm_le_y
      have hφ_nn : 0 ≤ φ (m : ℝ) := by linarith [hφ_ge1 (m : ℝ) hm_ge1]
      have hmul : C₀' * (m : ℝ) * φ (m : ℝ) ≤ C₀' * y * φ y := by
        calc C₀' * (m : ℝ) * φ (m : ℝ)
            ≤ C₀' * y * φ (m : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le_y hC₀'_nn) hφ_nn
          _ ≤ C₀' * y * φ y :=
              mul_le_mul_of_nonneg_left hφ_le (mul_nonneg hC₀'_nn (by linarith))
      exact le_trans hEm hmul
    have hdiff_nn : ∀ q : ℕ, 0 ≤ ((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k := fun q =>
      sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ q) k)
    have htele_k : ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) =
        (M : ℝ) ^ k - 1 := by
      have h1 : ∀ m : ℕ, 1 ≤ m →
          ∑ q ∈ Finset.Icc 1 (m - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) = (m : ℝ) ^ k - 1 := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ih =>
          rcases eq_or_ne r 0 with rfl | hr
          · simp
          · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
            simp only [Nat.add_sub_cancel]
            have hstep : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hstep, Finset.sum_insert (by simp; omega), ih hr1]
            ring
      exact h1 M hM1
    have hsum_err : |∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q| ≤
        ((M : ℝ) ^ k - 1) * (C₀' * y * φ y) := by
      calc |∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q|
          ≤ ∑ q ∈ Finset.Icc 1 (M - 1), |(((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * (C₀' * y * φ y) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [abs_mul, abs_of_nonneg (hdiff_nn q)]
            exact mul_le_mul_of_nonneg_left
              (hE_le q (Finset.mem_Icc.mp hq).1 (by have := (Finset.mem_Icc.mp hq).2; omega))
              (hdiff_nn q)
        _ = ((M : ℝ) ^ k - 1) * (C₀' * y * φ y) := by rw [← Finset.sum_mul, htele_k]
    have hlead : |(M : ℝ) ^ k * E M| ≤ (M : ℝ) ^ k * (C₀' * y * φ y) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) k)]
      exact mul_le_mul_of_nonneg_left (hE_le M hM1 le_rfl) (pow_nonneg (Nat.cast_nonneg _) k)
    have hM_pow_k : (M : ℝ) ^ k ≤ y ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le k
    have hCyφ_nn : 0 ≤ C₀' * y * φ y :=
      mul_nonneg (mul_nonneg hC₀'_nn (by linarith)) (by linarith [hφ_ge1 y hy])
    calc |(M : ℝ) ^ k * E M -
            ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q|
        ≤ |(M : ℝ) ^ k * E M| +
            |∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q| :=
          abs_sub _ _
      _ ≤ (M : ℝ) ^ k * (C₀' * y * φ y) + ((M : ℝ) ^ k - 1) * (C₀' * y * φ y) := by linarith
      _ ≤ 2 * (M : ℝ) ^ k * (C₀' * y * φ y) := by linarith
      _ ≤ 2 * y ^ k * (C₀' * y * φ y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_pow_k (by norm_num)) hCyφ_nn
      _ = 2 * C₀' * y ^ (k + 1) * φ y := by rw [pow_succ]; ring
  rw [hG_eq]
  have htri : |(∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k * (Mmain q - Mmain (q - 1))) +
      ((M : ℝ) ^ k * E M -
        ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q) -
      (Real.pi ^ 2 / (6 * ((k + 2 : ℕ) : ℝ))) * y ^ (k + 2)| ≤
      |(∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k * (Mmain q - Mmain (q - 1))) -
        (Real.pi ^ 2 / (6 * ((k + 2 : ℕ) : ℝ))) * y ^ (k + 2)| +
      |(M : ℝ) ^ k * E M -
        ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q| := by
    have hrew : (∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k * (Mmain q - Mmain (q - 1))) +
        ((M : ℝ) ^ k * E M -
          ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q) -
        (Real.pi ^ 2 / (6 * ((k + 2 : ℕ) : ℝ))) * y ^ (k + 2) =
        ((∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ k * (Mmain q - Mmain (q - 1))) -
          (Real.pi ^ 2 / (6 * ((k + 2 : ℕ) : ℝ))) * y ^ (k + 2)) +
        ((M : ℝ) ^ k * E M -
          ∑ q ∈ Finset.Icc 1 (M - 1), (((q + 1 : ℕ) : ℝ) ^ k - (q : ℝ) ^ k) * E q) := by ring
    rw [hrew]
    exact abs_add_le _ _
  have hφy1 : 1 ≤ φ y := hφ_ge1 y hy
  have hcoeff_nn : 0 ≤ Real.pi ^ 2 / 4 * y ^ (k + 1) := by positivity
  have h1_le_φ : Real.pi ^ 2 / 4 * y ^ (k + 1) ≤ Real.pi ^ 2 / 4 * y ^ (k + 1) * φ y :=
    le_mul_of_one_le_right hcoeff_nn hφy1
  dsimp only [C₂]
  linarith

private lemma floor_div_nat_eq_div {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hd]
    exact Nat.le_floor (by
      have h1 : (⌊x / (d : ℝ)⌋₊ : ℝ) ≤ x / (d : ℝ) := Nat.floor_le (div_nonneg hx hd_pos.le)
      have h2 := (le_div_iff₀ hd_pos).mp h1
      exact_mod_cast h2)
  · apply Nat.le_floor
    rw [le_div_iff₀ hd_pos]
    have h1 : (⌊x⌋₊ / d : ℕ) * d ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ d
    calc ((⌊x⌋₊ / d : ℕ) : ℝ) * (d : ℝ) = (((⌊x⌋₊ / d : ℕ) * d : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ x := Nat.floor_le hx

private lemma part3 :
    ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 1) → (∀ x : ℝ, 1 ≤ x → 1 ≤ φ x) →
      (∃ C₀ : ℝ, ∀ x : ℝ, 1 ≤ x →
        |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 m : ℝ)) -
          (Real.pi ^ 2 / 12) * x ^ 2| ≤ C₀ * x * φ x) →
      ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
        |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (sublatticeCount n m : ℝ)) -
          (x ^ n / (n : ℝ)) * (∏ l ∈ Finset.Icc 2 n, (riemannZeta (l : ℂ)).re)| ≤
          C * x ^ (n - 1) * φ x := by
  intro n hn φ hφ_mono hφ_ge1 ⟨C₀, hC₀⟩
  let k : ℕ := n - 2
  have hk1 : 1 ≤ k := by omega
  have hnk : k + 2 = n := by omega
  have hn1 : n - 1 = k + 1 := by omega
  obtain ⟨C₂, hC₂_nn, hG_bound⟩ := weightedSigma_sum_bound hk1 hφ_mono hφ_ge1 hC₀
  have hsum_n := sublatticeCount_real_hasSum (r := k) (a := n) (by omega)
  have hsum_n1 := sublatticeCount_real_hasSum (r := k) (a := n - 1) (by omega)
  let Z1 : ℝ := ∏ l ∈ Finset.Icc 2 (n - 1), (riemannZeta (l : ℂ)).re
  have hsum_n1_eq : ∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ (n - 1) = Z1 := by
    have hidx : (n - 1) - k + 1 = 2 := by omega
    rw [hidx] at hsum_n1
    exact hsum_n1.tsum_eq
  have hZ1_nn : 0 ≤ Z1 := by
    rw [← hsum_n1_eq]
    exact tsum_nonneg fun d => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hsum_n_eq : ∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n =
      ∏ l ∈ Finset.Icc 3 n, (riemannZeta (l : ℂ)).re := by
    have hidx : n - k + 1 = 3 := by omega
    rw [hidx] at hsum_n
    exact hsum_n.tsum_eq
  have hprod_split : (Real.pi ^ 2 / 6) * (∏ l ∈ Finset.Icc 3 n, (riemannZeta (l : ℂ)).re) =
      ∏ l ∈ Finset.Icc 2 n, (riemannZeta (l : ℂ)).re := by
    have hIcc : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), Nat.cast_ofNat, riemannZeta_two_re]
  let C : ℝ := (Real.pi ^ 2 / (6 * (n : ℝ)) + C₂) * Z1
  refine ⟨C, fun x hx => ?_⟩
  let N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hconv_sum : ∑ m ∈ Finset.Icc 1 N, (sublatticeCount n m : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) *
        ∑ q ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (weightedSigma k q : ℝ) := by
    have hfn : sublatticeCount n = sublatticeCount k * weightedSigma k := by
      rw [← hnk]; exact sublatticeCount_eq_mul_weightedSigma k
    rw [hfn, sum_Icc_mul_arithmeticFunction]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [floor_div_nat_eq_div (by linarith) (Finset.mem_Icc.mp hd).1]
  let c_n : ℝ := Real.pi ^ 2 / (6 * (n : ℝ))
  have hc_n_nn : 0 ≤ c_n := by positivity
  let R : ℕ → ℝ := fun d =>
    (∑ q ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (weightedSigma k q : ℝ)) - c_n * (x / (d : ℝ)) ^ n
  have hsplit_main : ∑ m ∈ Finset.Icc 1 N, (sublatticeCount n m : ℝ) -
      (x ^ n / (n : ℝ)) * (∏ l ∈ Finset.Icc 2 n, (riemannZeta (l : ℂ)).re) =
      (∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) * R d) -
      c_n * x ^ n * ((∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) -
        ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) := by
    have hmain_rew : (x ^ n / (n : ℝ)) * (∏ l ∈ Finset.Icc 2 n, (riemannZeta (l : ℂ)).re) =
        c_n * x ^ n * (∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) := by
      rw [hsum_n_eq, ← hprod_split]
      dsimp only [c_n]
      ring
    rw [hconv_sum, hmain_rew]
    have hsum_R : ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) * R d =
        (∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) *
          ∑ q ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (weightedSigma k q : ℝ)) -
        c_n * x ^ n * ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n := by
      dsimp only [R]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [div_pow]
      ring
    linarith
  have htail_bound : c_n * x ^ n * ((∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) -
      ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) ≤
      c_n * Z1 * x ^ (n - 1) := by
    have hrange_eq : ∑ d ∈ Finset.range (N + 1), (sublatticeCount k d : ℝ) / (d : ℝ) ^ n =
        ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n := by
      have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp)]
      simp [zero_pow (by omega : n ≠ 0)]
    have htail_eq : (∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) -
        ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n =
        ∑' d : ℕ, (sublatticeCount k (d + (N + 1)) : ℝ) / ((d + (N + 1) : ℕ) : ℝ) ^ n := by
      rw [← hrange_eq]
      have hsplit := hsum_n.summable.sum_add_tsum_nat_add (N + 1)
      exact sub_eq_of_eq_add' hsplit.symm
    rw [htail_eq]
    have hshift_n1 : Summable (fun d : ℕ => (sublatticeCount k (d + (N + 1)) : ℝ) /
        ((d + (N + 1) : ℕ) : ℝ) ^ (n - 1)) :=
      (summable_nat_add_iff
        (f := fun d : ℕ => (sublatticeCount k d : ℝ) / (d : ℝ) ^ (n - 1)) (N + 1)).mpr
        hsum_n1.summable
    have hshift_n : Summable (fun d : ℕ => (sublatticeCount k (d + (N + 1)) : ℝ) /
        ((d + (N + 1) : ℕ) : ℝ) ^ n) :=
      (summable_nat_add_iff
        (f := fun d : ℕ => (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) (N + 1)).mpr
        hsum_n.summable
    have hle_tail : ∑' d : ℕ, (sublatticeCount k (d + (N + 1)) : ℝ) / ((d + (N + 1) : ℕ) : ℝ) ^ n ≤
        (1 / x) * ∑' d : ℕ, (sublatticeCount k (d + (N + 1)) : ℝ) / ((d + (N + 1) : ℕ) : ℝ) ^ (n - 1) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun d => ?_) hshift_n (hshift_n1.mul_left (1 / x))
      have hd_gt : x < ((d + (N + 1) : ℕ) : ℝ) := by
        have : (N : ℝ) + 1 ≤ ((d + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ d + (N + 1))
        linarith
      have hpow_split : ((d + (N + 1) : ℕ) : ℝ) ^ n =
          ((d + (N + 1) : ℕ) : ℝ) * ((d + (N + 1) : ℕ) : ℝ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hd_pos : (0 : ℝ) < ((d + (N + 1) : ℕ) : ℝ) := by positivity
      have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
      rw [hpow_split, one_div_mul_eq_div, div_div, mul_comm _ x, div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact inv_anti₀ (mul_pos hx_pos (pow_pos hd_pos (n - 1)))
        (mul_le_mul_of_nonneg_right hd_gt.le (pow_nonneg hd_pos.le (n - 1)))
    have htail_le_Z1 : ∑' d : ℕ, (sublatticeCount k (d + (N + 1)) : ℝ) / ((d + (N + 1) : ℕ) : ℝ) ^ (n - 1) ≤ Z1 := by
      rw [← hsum_n1_eq]
      have hsplit := hsum_n1.summable.sum_add_tsum_nat_add (N + 1)
      have hpart_nn : 0 ≤ ∑ d ∈ Finset.range (N + 1), (sublatticeCount k d : ℝ) / (d : ℝ) ^ (n - 1) :=
        Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
      calc ∑' d : ℕ, (sublatticeCount k (d + (N + 1)) : ℝ) / ((d + (N + 1) : ℕ) : ℝ) ^ (n - 1)
          ≤ (∑ d ∈ Finset.range (N + 1), (sublatticeCount k d : ℝ) / (d : ℝ) ^ (n - 1)) +
              ∑' d : ℕ, (sublatticeCount k (d + (N + 1)) : ℝ) / ((d + (N + 1) : ℕ) : ℝ) ^ (n - 1) :=
            le_add_of_nonneg_left hpart_nn
        _ = ∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ (n - 1) := hsplit
    have hx_split : x ^ n * (1 / x) = x ^ (n - 1) := by
      have hx_ne : x ≠ 0 := by linarith
      have : x ^ n = x * x ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [this]
      field_simp [hx_ne]
    calc c_n * x ^ n * ∑' d : ℕ, (sublatticeCount k (d + (N + 1)) : ℝ) / ((d + (N + 1) : ℕ) : ℝ) ^ n
        ≤ c_n * x ^ n * ((1 / x) * ∑' d : ℕ, (sublatticeCount k (d + (N + 1)) : ℝ) / ((d + (N + 1) : ℕ) : ℝ) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hle_tail (mul_nonneg hc_n_nn (pow_nonneg (by linarith) _))
      _ = c_n * (x ^ n * (1 / x)) * ∑' d : ℕ, (sublatticeCount k (d + (N + 1)) : ℝ) / ((d + (N + 1) : ℕ) : ℝ) ^ (n - 1) := by ring
      _ = c_n * x ^ (n - 1) * ∑' d : ℕ, (sublatticeCount k (d + (N + 1)) : ℝ) / ((d + (N + 1) : ℕ) : ℝ) ^ (n - 1) := by rw [hx_split]
      _ ≤ c_n * x ^ (n - 1) * Z1 :=
          mul_le_mul_of_nonneg_left htail_le_Z1 (mul_nonneg hc_n_nn (pow_nonneg (by linarith) _))
      _ = c_n * Z1 * x ^ (n - 1) := by ring
  have htail_nn : 0 ≤ c_n * x ^ n * ((∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) -
      ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) := by
    refine mul_nonneg (mul_nonneg hc_n_nn (pow_nonneg (by linarith) _)) ?_
    have hle := hsum_n.summable.sum_le_tsum (Finset.Icc 1 N)
      (fun d _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    linarith
  have hR_sum_bound : |∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) * R d| ≤
      C₂ * Z1 * x ^ (n - 1) * φ x := by
    have hterm_le : ∀ d ∈ Finset.Icc 1 N,
        |(sublatticeCount k d : ℝ) * R d| ≤
          C₂ * x ^ (n - 1) * φ x * ((sublatticeCount k d : ℝ) / (d : ℝ) ^ (n - 1)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hxd_ge1 : 1 ≤ x / (d : ℝ) := by
        rw [one_le_div hd_pos]
        exact le_trans (by exact_mod_cast hdN) hN_le
      have hxd_le : x / (d : ℝ) ≤ x := div_le_self (by linarith) (by exact_mod_cast hd1)
      have hRd := hG_bound (x / (d : ℝ)) hxd_ge1
      rw [hnk] at hRd
      have hRd' : |R d| ≤ C₂ * (x / (d : ℝ)) ^ (n - 1) * φ x := by
        have hφ_le : φ (x / (d : ℝ)) ≤ φ x := hφ_mono hxd_ge1 hx hxd_le
        have hpow_nn : 0 ≤ (x / (d : ℝ)) ^ (n - 1) := pow_nonneg (by linarith) _
        have hC2_pow : 0 ≤ C₂ * (x / (d : ℝ)) ^ (n - 1) := mul_nonneg hC₂_nn hpow_nn
        have h1 : |R d| ≤ C₂ * (x / (d : ℝ)) ^ (n - 1) * φ (x / (d : ℝ)) := by
          dsimp only [R, c_n]
          rwa [hn1]
        exact le_trans h1 (mul_le_mul_of_nonneg_left hφ_le hC2_pow)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (sublatticeCount k d : ℝ) * |R d|
          ≤ (sublatticeCount k d : ℝ) * (C₂ * (x / (d : ℝ)) ^ (n - 1) * φ x) :=
            mul_le_mul_of_nonneg_left hRd' (Nat.cast_nonneg _)
        _ = C₂ * x ^ (n - 1) * φ x * ((sublatticeCount k d : ℝ) / (d : ℝ) ^ (n - 1)) := by
            rw [div_pow]; ring
    have hsum_Icc_le : ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ (n - 1) ≤ Z1 := by
      rw [← hsum_n1_eq]
      exact hsum_n1.summable.sum_le_tsum (Finset.Icc 1 N)
        (fun d _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    have hφ_nn : 0 ≤ φ x := by linarith [hφ_ge1 x hx]
    calc |∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) * R d|
        ≤ ∑ d ∈ Finset.Icc 1 N, |(sublatticeCount k d : ℝ) * R d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N,
            C₂ * x ^ (n - 1) * φ x * ((sublatticeCount k d : ℝ) / (d : ℝ) ^ (n - 1)) :=
          Finset.sum_le_sum hterm_le
      _ = C₂ * x ^ (n - 1) * φ x *
            ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ (n - 1) := by
          rw [← Finset.mul_sum]
      _ ≤ C₂ * x ^ (n - 1) * φ x * Z1 :=
          mul_le_mul_of_nonneg_left hsum_Icc_le
            (mul_nonneg (mul_nonneg hC₂_nn (pow_nonneg (by linarith) _)) hφ_nn)
      _ = C₂ * Z1 * x ^ (n - 1) * φ x := by ring
  rw [hsplit_main]
  have htri : |(∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) * R d) -
      c_n * x ^ n * ((∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) -
        ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n)| ≤
      |∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) * R d| +
      c_n * x ^ n * ((∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) -
        ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) := by
    calc _ ≤ |∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) * R d| +
          |c_n * x ^ n * ((∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) -
            ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n)| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg htail_nn]
  have hφx1 : 1 ≤ φ x := hφ_ge1 x hx
  have htail_φ : c_n * Z1 * x ^ (n - 1) ≤ c_n * Z1 * x ^ (n - 1) * φ x :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg hc_n_nn hZ1_nn) (pow_nonneg (by linarith) _)) hφx1
  calc |(∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) * R d) -
          c_n * x ^ n * ((∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) -
            ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n)|
      ≤ |∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) * R d| +
          c_n * x ^ n * ((∑' d : ℕ, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) -
            ∑ d ∈ Finset.Icc 1 N, (sublatticeCount k d : ℝ) / (d : ℝ) ^ n) := htri
    _ ≤ C₂ * Z1 * x ^ (n - 1) * φ x + c_n * Z1 * x ^ (n - 1) := add_le_add hR_sum_bound htail_bound
    _ ≤ C₂ * Z1 * x ^ (n - 1) * φ x + c_n * Z1 * x ^ (n - 1) * φ x := add_le_add le_rfl htail_φ
    _ = C * x ^ (n - 1) * φ x := by dsimp only [C, c_n]; ring

/-! ### Section 4: Ofir Gorodetsky's sharpness barrier (`part4`) -/

private lemma sublatticeCount_one (n : ℕ) : sublatticeCount n 1 = 1 := by
  induction n with
  | zero => simp [sublatticeCount]
  | succ k ih =>
    change (sublatticeCount k * ArithmeticFunction.pow k) 1 = 1
    rw [ArithmeticFunction.mul_apply]
    simp [ih, ArithmeticFunction.pow_apply]

private lemma sublatticeCount_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    sublatticeCount n p = ∑ j ∈ Finset.range n, p ^ j := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    change (1 : ArithmeticFunction ℕ) p = 0
    rw [ArithmeticFunction.one_apply]
    simp [hp.ne_one]
  | succ k ih =>
    change (sublatticeCount k * ArithmeticFunction.pow k) p = _
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun a b => sublatticeCount k a * (ArithmeticFunction.pow k) b),
      hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.div_one, Nat.div_self hp.pos,
      sublatticeCount_one, ih, Finset.sum_range_succ]
    simp only [ArithmeticFunction.pow_apply, hp.ne_zero, one_ne_zero, and_false, if_false,
      one_pow, one_mul, mul_one]
    ring

private lemma part4 :
    ∀ n : ℕ, 2 ≤ n →
      ¬ Filter.Tendsto
        (fun x : ℝ =>
          ((∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (sublatticeCount n m : ℝ)) -
            (x ^ n / (n : ℝ)) * (∏ l ∈ Finset.Icc 2 n, (riemannZeta (l : ℂ)).re)) /
            x ^ (n - 1))
        Filter.atTop (nhds 0) := by
  intro n hn htend
  let P : ℝ := ∏ l ∈ Finset.Icc 2 n, (riemannZeta (l : ℂ)).re
  have hP_gt1 : 1 < P := by
    dsimp only [P]
    have hIcc : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), Nat.cast_ofNat]
    have h2 : 1 < (riemannZeta (2 : ℂ)).re := riemannZeta_nat_re_gt_one le_rfl
    have hrest : 1 ≤ ∏ l ∈ Finset.Icc 3 n, (riemannZeta (l : ℂ)).re :=
      Finset.one_le_prod fun l hl => (riemannZeta_nat_re_gt_one (by have := (Finset.mem_Icc.mp hl).1; omega)).le
    exact lt_of_lt_of_le h2 (le_mul_of_one_le_right (by linarith) hrest)
  have hP_pos : 0 < P := by linarith
  let ε : ℝ := (P - 1) / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨X, hX⟩ := htend ε hε_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (max X 2) (max ((n : ℝ) / ε) ((n : ℝ) * P / ε)))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M₀ + 2)
  have hp_gt : max (max X 2) (max ((n : ℝ) / ε) ((n : ℝ) * P / ε)) < (p : ℝ) := by
    have : (M₀ : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : M₀ < p)
    linarith
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp1_ge_X : X ≤ ((p - 1 : ℕ) : ℝ) := by
    have h1 : X < (M₀ : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM₀
    have h2 : (M₀ : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ ≤ p - 1)
    linarith
  have hp_ge_X : X ≤ (p : ℝ) := by
    have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    linarith
  have hEp := hX (p : ℝ) hp_ge_X
  have hEp1 := hX ((p - 1 : ℕ) : ℝ) hp1_ge_X
  rw [Real.dist_eq, sub_zero, Nat.floor_natCast] at hEp hEp1
  let F : ℕ → ℝ := fun m => ∑ j ∈ Finset.Icc 1 m, (sublatticeCount n j : ℝ)
  let Err : ℕ → ℝ := fun m => F m - ((m : ℝ) ^ n / (n : ℝ)) * P
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hErr_p : |Err p| / (p : ℝ) ^ (n - 1) < ε := by
    have : |Err p / (p : ℝ) ^ (n - 1)| < ε := hEp
    rwa [abs_div, abs_of_pos (pow_pos hp_pos _)] at this
  have hErr_p1 : |Err (p - 1)| / (p : ℝ) ^ (n - 1) < ε := by
    have h1 : |Err (p - 1)| / ((p - 1 : ℕ) : ℝ) ^ (n - 1) < ε := by
      have : |Err (p - 1) / ((p - 1 : ℕ) : ℝ) ^ (n - 1)| < ε := hEp1
      rwa [abs_div, abs_of_pos (pow_pos hp1_pos _)] at this
    have hpow_le : ((p - 1 : ℕ) : ℝ) ^ (n - 1) ≤ (p : ℝ) ^ (n - 1) :=
      pow_le_pow_left₀ hp1_pos.le (by exact_mod_cast Nat.sub_le p 1) _
    have hdiv_le : |Err (p - 1)| / (p : ℝ) ^ (n - 1) ≤ |Err (p - 1)| / ((p - 1 : ℕ) : ℝ) ^ (n - 1) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hp1_pos _) hpow_le
    linarith
  have hfp_eq : (sublatticeCount n p : ℝ) = F p - F (p - 1) := by
    dsimp only [F]
    have hsplit : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    ring
  have hfp_upper : (sublatticeCount n p : ℝ) / (p : ℝ) ^ (n - 1) < 1 + ε := by
    rw [sublatticeCount_prime n hp_prime, Nat.cast_sum]
    have hsplit : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_pow, add_div,
      div_self (pow_pos hp_pos _).ne']
    have hrest_le : (∑ j ∈ Finset.range (n - 1), ((p ^ j : ℕ) : ℝ)) / (p : ℝ) ^ (n - 1) ≤
        ((n - 1 : ℕ) : ℝ) / (p : ℝ) := by
      rw [Finset.sum_div]
      calc ∑ j ∈ Finset.range (n - 1), ((p ^ j : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)
          ≤ ∑ _j ∈ Finset.range (n - 1), (1 : ℝ) / (p : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [Nat.cast_pow, div_le_div_iff₀ (pow_pos hp_pos _) hp_pos, one_mul]
            have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
            calc (p : ℝ) ^ j * (p : ℝ) = (p : ℝ) ^ (j + 1) := (pow_succ _ _).symm
              _ ≤ (p : ℝ) ^ (n - 1) := pow_le_pow_right₀ hp_ge1 (by omega)
        _ = ((n - 1 : ℕ) : ℝ) / (p : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
    have hn_over_p : ((n - 1 : ℕ) : ℝ) / (p : ℝ) < ε := by
      have h1 : (n : ℝ) / ε < (p : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hp_gt
      have h2 : (n : ℝ) / (p : ℝ) < ε := (div_lt_iff₀ hp_pos).mpr ((div_lt_iff₀ hε_pos).mp h1 |>.trans_eq (mul_comm _ _))
      have h3 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have h4 : ((n - 1 : ℕ) : ℝ) / (p : ℝ) ≤ (n : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_right h3 hp_pos.le
      linarith
    linarith
  have hfp_lower : P - 3 * ε < (sublatticeCount n p : ℝ) / (p : ℝ) ^ (n - 1) := by
    have hdiff_pow : ((p : ℝ) ^ n - ((p - 1 : ℕ) : ℝ) ^ n) / ((n : ℝ) * (p : ℝ) ^ (n - 1)) ≥
        1 - ((n - 1 : ℕ) : ℝ) / (p : ℝ) := by
      have hgeom : (p : ℝ) ^ n - ((p - 1 : ℕ) : ℝ) ^ n =
          ∑ j ∈ Finset.range n, (p : ℝ) ^ j * ((p - 1 : ℕ) : ℝ) ^ (n - 1 - j) := by
        have h := geom_sum₂_mul (p : ℝ) ((p - 1 : ℕ) : ℝ) n
        have hsub1 : (p : ℝ) - ((p - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one]; ring
        rw [hsub1, mul_one] at h
        exact h.symm
      have hge_n : (n : ℝ) * ((p - 1 : ℕ) : ℝ) ^ (n - 1) ≤ (p : ℝ) ^ n - ((p - 1 : ℕ) : ℝ) ^ n := by
        rw [hgeom]
        calc (n : ℝ) * ((p - 1 : ℕ) : ℝ) ^ (n - 1)
            = ∑ _j ∈ Finset.range n, ((p - 1 : ℕ) : ℝ) ^ (n - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range n, (p : ℝ) ^ j * ((p - 1 : ℕ) : ℝ) ^ (n - 1 - j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_range] at hj
              calc ((p - 1 : ℕ) : ℝ) ^ (n - 1)
                  = ((p - 1 : ℕ) : ℝ) ^ j * ((p - 1 : ℕ) : ℝ) ^ (n - 1 - j) := by
                    rw [← pow_add, Nat.add_sub_of_le (by omega)]
                _ ≤ (p : ℝ) ^ j * ((p - 1 : ℕ) : ℝ) ^ (n - 1 - j) :=
                    mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ hp1_pos.le (by exact_mod_cast Nat.sub_le p 1) j)
                      (pow_nonneg hp1_pos.le _)
      have hbern : 1 - ((n - 1 : ℕ) : ℝ) / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ (n - 1) := by
        have h := one_add_mul_le_pow (a := -(1 / (p : ℝ))) (by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
          have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
          linarith) (n - 1)
        have heq1 : 1 + -(1 / (p : ℝ)) = 1 - 1 / (p : ℝ) := by ring
        have heq2 : 1 + ((n - 1 : ℕ) : ℝ) * -(1 / (p : ℝ)) = 1 - ((n - 1 : ℕ) : ℝ) / (p : ℝ) := by ring
        rw [heq1, heq2] at h
        exact h
      have hratio : (1 - 1 / (p : ℝ)) ^ (n - 1) = (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ (n - 1) := by
        congr 1
        rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one]
        field_simp [hp_pos.ne']
      rw [hratio, div_pow] at hbern
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      calc 1 - ((n - 1 : ℕ) : ℝ) / (p : ℝ)
          ≤ ((p - 1 : ℕ) : ℝ) ^ (n - 1) / (p : ℝ) ^ (n - 1) := hbern
        _ = (n : ℝ) * ((p - 1 : ℕ) : ℝ) ^ (n - 1) / ((n : ℝ) * (p : ℝ) ^ (n - 1)) := by
            field_simp [hn_pos.ne', (pow_pos hp_pos _).ne']
        _ ≤ ((p : ℝ) ^ n - ((p - 1 : ℕ) : ℝ) ^ n) / ((n : ℝ) * (p : ℝ) ^ (n - 1)) :=
            div_le_div_of_nonneg_right hge_n (mul_pos hn_pos (pow_pos hp_pos _)).le
    have hP_err : P * (((n - 1 : ℕ) : ℝ) / (p : ℝ)) < ε := by
      have h1 : (n : ℝ) * P / ε < (p : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hp_gt
      have h2 : (n : ℝ) * P / (p : ℝ) < ε :=
        (div_lt_iff₀ hp_pos).mpr ((div_lt_iff₀ hε_pos).mp h1 |>.trans_eq (mul_comm _ _))
      have h3 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have h4 : P * (((n - 1 : ℕ) : ℝ) / (p : ℝ)) ≤ (n : ℝ) * P / (p : ℝ) := by
        rw [mul_div_assoc', mul_comm P]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hP_pos.le) hp_pos.le
      linarith
    have hdecomp : (sublatticeCount n p : ℝ) / (p : ℝ) ^ (n - 1) =
        P * (((p : ℝ) ^ n - ((p - 1 : ℕ) : ℝ) ^ n) / ((n : ℝ) * (p : ℝ) ^ (n - 1))) +
        Err p / (p : ℝ) ^ (n - 1) - Err (p - 1) / (p : ℝ) ^ (n - 1) := by
      rw [hfp_eq]
      dsimp only [Err]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hp_pow_ne : (p : ℝ) ^ (n - 1) ≠ 0 := (pow_pos hp_pos _).ne'
      field_simp [hn_ne, hp_pow_ne]
      ring
    have hEp_lb : -ε < Err p / (p : ℝ) ^ (n - 1) := by
      have := (abs_lt.mp (by rwa [← abs_of_pos (pow_pos hp_pos (n - 1)), ← abs_div] at hErr_p)).1
      exact this
    have hEp1_ub : Err (p - 1) / (p : ℝ) ^ (n - 1) < ε := by
      have := (abs_lt.mp (by rwa [← abs_of_pos (pow_pos hp_pos (n - 1)), ← abs_div] at hErr_p1)).2
      exact this
    have hmain_lb : P - ε < P * (((p : ℝ) ^ n - ((p - 1 : ℕ) : ℝ) ^ n) / ((n : ℝ) * (p : ℝ) ^ (n - 1))) := by
      have h1 : P * (1 - ((n - 1 : ℕ) : ℝ) / (p : ℝ)) ≤
          P * (((p : ℝ) ^ n - ((p - 1 : ℕ) : ℝ) ^ n) / ((n : ℝ) * (p : ℝ) ^ (n - 1))) :=
        mul_le_mul_of_nonneg_left hdiff_pow hP_pos.le
      linarith
    linarith
  dsimp only [ε] at hfp_upper hfp_lower
  linarith

end OMA.Mo468427C2

theorem OMA.solution : type_of% @OMA.S_mo_468427_c2.main :=
  ⟨OMA.Mo468427C2.part1, OMA.Mo468427C2.part2, OMA.Mo468427C2.part3, OMA.Mo468427C2.part4⟩
