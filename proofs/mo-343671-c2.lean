import OMAStatements.S_mo_343671_c2
import Mathlib

/-!
Proof of mo-343671-c2.

Adapts the multiplicative proof of A(4x) = -S(4x) + 6 S(2x) - 4 S(x) from mo-343671
(originally by @yhay81, shortened by @bobcy2015), then proves:
- the exact normalized error-term relation R'(x) = -(R(x) - 3 R(x/2) + R(x/4)) for x > 0,
- the classical O(log x) bounds for R and R' via the Dirichlet hyperbola sum identity
  S(x) = sum_{1 <= q <= floor(x)} floor(x/q) (floor(x/q) + 1) / 2 and hasSum_zeta_two,
- Hardy-Wright's sigma(n) = Omega(n log log n) along n = k!,
- Greg Martin's general jump-principle Omega-theorem for partial sums minus a continuous
  function,
- the Omega(log log x) lower bounds for both R and R' over N and R, together with
  unbounded positive and negative step jumps of R'(n) - ((n-1)/n) R'(n-1) of order
  log log n at n = k! and n = (2k - 1)!! respectively.
-/

namespace OMA.S_mo_343671_c2_Proof

open OMA.S_mo_343671_c2 ArithmeticFunction Nat Finset

/-! ### Part 1: Parent identity A(4x) = -S(4x) + 6 S(2x) - 4 S(x) -/

private def s (n : ℕ) : ℤ := (ArithmeticFunction.sigma 1 n : ℤ)

private lemma s_two_pow (k : ℕ) : s (2 ^ k) = 2 ^ (k + 1) - 1 := by
  unfold s
  rw [sigma_one_apply_prime_pow prime_two]
  push_cast
  have h := geom_sum_mul (2 : ℤ) (k + 1)
  norm_num at h
  exact h

private lemma s_mul (k o : ℕ) (ho : Odd o) : s (2 ^ k * o) = (2 ^ (k + 1) - 1) * s o := by
  unfold s
  have hc : Coprime (2 ^ k) o :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.2 ho)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  push_cast
  rw [← s, s_two_pow]

private lemma s_key (m : ℕ) : s (2 * m) + 2 * (if Even m then s (m / 2) else 0) = 3 * s m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [s]
  obtain ⟨k, o, ho, rfl⟩ := exists_eq_two_pow_mul_odd hm.ne'
  have h2 : 2 * (2 ^ k * o) = 2 ^ (k + 1) * o := by ring
  rw [h2, s_mul _ _ ho, s_mul _ _ ho]
  rcases k with _ | k
  · have hne : ¬ Even (2 ^ 0 * o) := by simpa using Nat.not_even_iff_odd.2 ho
    rw [if_neg hne]
    ring
  · have he : Even (2 ^ (k + 1) * o) := ⟨2 ^ k * o, by ring⟩
    rw [if_pos he]
    have hd : 2 ^ (k + 1) * o / 2 = 2 ^ k * o := by
      have hmul : 2 ^ (k + 1) * o = 2 * (2 ^ k * o) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hd, s_mul _ _ ho]
    ring

private lemma ev_sum (f : ℕ → ℤ) : ∀ N : ℕ,
    ∑ n ∈ Icc 1 N, (if Even n then f (n / 2) else 0) = ∑ j ∈ Icc 1 (N / 2), f j
  | 0 => by simp
  | N + 1 => by
    rw [sum_Icc_succ_top (by omega), ev_sum f N]
    rcases even_or_odd N with hN | hN
    · have h1 : ¬ Even (N + 1) := by rw [even_add_one]; exact not_not.2 hN
      have h2 : (N + 1) / 2 = N / 2 := by obtain ⟨r, rfl⟩ := hN; omega
      rw [if_neg h1, h2, add_zero]
    · have h1 : Even (N + 1) := Nat.even_add_one.2 (Nat.not_even_iff_odd.2 hN)
      have h2 : (N + 1) / 2 = N / 2 + 1 := by obtain ⟨r, rfl⟩ := hN; omega
      rw [if_pos h1, h2, sum_Icc_succ_top (by omega)]

private lemma A_add_S (N : ℕ) :
    ∑ n ∈ Icc 1 N, (-1) ^ n * s n + ∑ n ∈ Icc 1 N, s n =
      2 * ∑ j ∈ Icc 1 (N / 2), s (2 * j) := by
  rw [← ev_sum (fun j => s (2 * j)) N, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rcases even_or_odd n with hn | hn
  · rw [if_pos hn, hn.neg_one_pow, two_mul_div_two_of_even hn]; ring
  · rw [if_neg (Nat.not_even_iff_odd.2 hn), hn.neg_one_pow]; ring

private lemma sum_double (M : ℕ) :
    ∑ j ∈ Icc 1 M, s (2 * j) =
      3 * ∑ j ∈ Icc 1 M, s j - 2 * ∑ j ∈ Icc 1 (M / 2), s j := by
  rw [← ev_sum s M, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hk := s_key j
  linarith

private lemma parent_identity (x : ℝ) : A (4 * x) = -S (4 * x) + 6 * S (2 * x) - 4 * S x := by
  have h1 : ⌊4 * x⌋₊ / 2 = ⌊2 * x⌋₊ := by
    rw [← floor_div_natCast]; congr 1; push_cast; ring
  have h2 : ⌊2 * x⌋₊ / 2 = ⌊x⌋₊ := by
    rw [← floor_div_natCast]; congr 1; push_cast; ring
  have hA := A_add_S ⌊4 * x⌋₊
  rw [h1, sum_double, h2] at hA
  unfold A S
  change ∑ n ∈ Icc 1 ⌊4 * x⌋₊, (-1) ^ n * s n =
    -∑ n ∈ Icc 1 ⌊4 * x⌋₊, s n + 6 * ∑ n ∈ Icc 1 ⌊2 * x⌋₊, s n -
      4 * ∑ n ∈ Icc 1 ⌊x⌋₊, s n
  linarith

/-! ### Part 2: Exact error-term relation R'(x) = -(R(x) - 3 R(x/2) + R(x/4)) -/

private lemma error_relation (x : ℝ) (hx : 0 < x) :
    R' x = -(R x - 3 * R (x / 2) + R (x / 4)) := by
  have hA := parent_identity (x / 4)
  have h4 : 4 * (x / 4) = x := by ring
  have h2 : 2 * (x / 4) = x / 2 := by ring
  rw [h4, h2] at hA
  have hAr : (A x : ℝ) = -(S x : ℝ) + 6 * (S (x / 2) : ℝ) - 4 * (S (x / 4) : ℝ) := by
    exact_mod_cast hA
  unfold R' R
  rw [hAr]
  have hxne : x ≠ 0 := hx.ne'
  field_simp [hxne]
  ring

/-! ### Part 3: Classical O(log x) bounds for R and R' -/

private lemma sum_Icc_nat (m : ℕ) :
    (∑ d ∈ Icc 1 m, (d : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private lemma div_succ_eq (N q : ℕ) (hq : 1 ≤ q) :
    (N + 1) / q = N / q + if q ∣ N + 1 then 1 else 0 := by
  by_cases hd : q ∣ N + 1
  · rw [if_pos hd]
    obtain ⟨k, hk⟩ := hd
    have hk1 : 1 ≤ k := by
      rcases k with _ | k
      · simp at hk
      · omega
    have h1 : (N + 1) / q = k := by
      rw [hk, Nat.mul_div_cancel_left _ (by omega)]
    have h2 : N / q = k - 1 := by
      have hN : N = q * (k - 1) + (q - 1) := by
        have : q * k = q * (k - 1) + q := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          ring
        omega
      rw [hN, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    omega
  · rw [if_neg hd, add_zero]
    have hmod : (N + 1) % q ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hrem : N % q + 1 < q := by
      have hlt : N % q < q := Nat.mod_lt N (by omega)
      by_contra hge
      have heq : N % q + 1 = q := by omega
      have hdiv : q ∣ N + 1 := by
        use N / q + 1
        have hdm := Nat.div_add_mod N q
        linarith
      exact hd hdiv
    have hN : N + 1 = q * (N / q) + (N % q + 1) := by
      have hdm := Nat.div_add_mod N q
      omega
    conv_lhs => rw [hN]
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, add_zero]

private lemma sum_divisors_div_self (n : ℕ) (hn : 1 ≤ n) :
    ∑ q ∈ n.divisors, n / q = ∑ d ∈ n.divisors, d := by
  refine Finset.sum_nbij (fun q => n / q) ?_ ?_ ?_ ?_
  · intro q hq
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hq).1, by omega⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have hd₁ : q₁ ∣ n := (Nat.mem_divisors.mp hq₁).1
    have hd₂ : q₂ ∣ n := (Nat.mem_divisors.mp hq₂).1
    have hq₁pos : 0 < q₁ := Nat.pos_of_dvd_of_pos hd₁ (by omega)
    have hmul₁ : q₁ * (n / q₁) = n := Nat.mul_div_cancel' hd₁
    have hmul₂ : q₂ * (n / q₂) = n := Nat.mul_div_cancel' hd₂
    have hdivpos : 0 < n / q₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₁) hq₁pos
    dsimp only at heq
    rw [heq] at hmul₁ hdivpos
    exact Nat.eq_of_mul_eq_mul_right hdivpos (hmul₁.trans hmul₂.symm)
  · intro d hd
    refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩, ?_⟩
    have hdd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdd (by omega)
    have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdd) hdpos
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdd
    exact Nat.div_eq_of_eq_mul_right hqpos hmul.symm
  · intro _ _; rfl

private lemma sum_sigma_nat (N : ℕ) :
    ∑ n ∈ Icc 1 N, ArithmeticFunction.sigma 1 n =
      ∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / q), d := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have hpad : ∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / q), d =
        ∑ q ∈ Icc 1 (N + 1), ∑ d ∈ Icc 1 (N / q), d := by
      rw [sum_Icc_succ_top (by omega)]
      have h0 : N / (N + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [h0]
    rw [hpad]
    have hstep : ∑ q ∈ Icc 1 (N + 1), ∑ d ∈ Icc 1 ((N + 1) / q), d =
        ∑ q ∈ Icc 1 (N + 1), ((∑ d ∈ Icc 1 (N / q), d) +
          if q ∣ N + 1 then (N + 1) / q else 0) := by
      refine sum_congr rfl fun q hq => ?_
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      rw [div_succ_eq N q hq1]
      by_cases hd : q ∣ N + 1
      · rw [if_pos hd, if_pos hd, sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le (N / q)))]
      · rw [if_neg hd, if_neg hd, add_zero, add_zero]
    rw [hstep, sum_add_distrib]
    congr 1
    rw [ArithmeticFunction.sigma_one_apply, ← sum_divisors_div_self (N + 1) (by omega)]
    rw [← Finset.sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [mem_divisors, mem_filter, mem_Icc]
    constructor
    · intro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.succ_pos N), Nat.le_of_dvd (Nat.succ_pos N) hd⟩, hd⟩
    · intro h
      exact ⟨h.2, Nat.succ_ne_zero N⟩

private lemma S_eq_sum_tri (x : ℝ) :
    (S x : ℝ) = ∑ q ∈ Icc 1 ⌊x⌋₊,
      ((⌊x⌋₊ / q : ℕ) : ℝ) * (((⌊x⌋₊ / q : ℕ) : ℝ) + 1) / 2 := by
  unfold S
  have h1 : ((∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 n : ℤ) : ℤ) : ℝ) =
      ((∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.sigma 1 n : ℕ) : ℝ) := by
    push_cast; rfl
  rw [h1, sum_sigma_nat ⌊x⌋₊]
  push_cast
  refine sum_congr rfl fun q _ => ?_
  exact sum_Icc_nat (⌊x⌋₊ / q)

private lemma abs_tri_sub_sq_half (u : ℝ) (hu : 0 ≤ u) (m : ℕ)
    (h1 : (m : ℝ) ≤ u) (h2 : u < (m : ℝ) + 1) :
    |((m : ℝ) * ((m : ℝ) + 1) / 2) - u ^ 2 / 2| ≤ u / 2 := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [abs_le]
  constructor
  · have : (0 : ℝ) ≤ ((m : ℝ) + 1 - u) * ((m : ℝ) + u) := by nlinarith
    linarith
  · have : (0 : ℝ) ≤ (u - (m : ℝ)) * (u + (m : ℝ) + 1) := by nlinarith
    linarith

private lemma harmonic_upper (N : ℕ) (hN : 1 ≤ N) :
    ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · rw [sum_Icc_succ_top (by omega)]
      have hih := ih hNpos
      have hNposr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      have hN1pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      have hlog : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤
          Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hstep := Real.one_sub_inv_le_log_of_pos (div_pos hN1pos hNposr)
        rw [Real.log_div hN1pos.ne' hNposr.ne'] at hstep
        have hinv : ((N + 1 : ℝ) / (N : ℝ))⁻¹ = (N : ℝ) / (N + 1 : ℝ) := inv_div _ _
        rw [hinv] at hstep
        have hsub : 1 - (N : ℝ) / (N + 1 : ℝ) = 1 / (N + 1 : ℝ) := by
          field_simp [hN1pos.ne']; ring
        push_cast
        linarith
      linarith

private lemma zeta_two_tail_bounds (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ Real.pi ^ 2 / 6 - ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2 ∧
    Real.pi ^ 2 / 6 - ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  have htend : Filter.Tendsto (fun M => ∑ q ∈ range M, (1 : ℝ) / (q : ℝ) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  have hbase : ∑ q ∈ range (N + 1), (1 : ℝ) / (q : ℝ) ^ 2 =
      ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2 := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ N + 1)]
    have hIco : Ico 1 (N + 1) = Icc 1 N := by
      ext q; simp only [mem_Ico, mem_Icc]; omega
    simp [hIco]
  have hsub : Filter.Tendsto
      (fun M => (∑ q ∈ range M, (1 : ℝ) / (q : ℝ) ^ 2) - ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 6 - ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2)) :=
    htend.sub tendsto_const_nhds
  constructor
  · refine ge_of_tendsto hsub ?_
    filter_upwards [Filter.eventually_ge_atTop (N + 1)] with M hM
    rw [← hbase, ← Finset.sum_Ico_eq_sub _ hM]
    exact Finset.sum_nonneg fun q _ => by positivity
  · refine le_of_tendsto hsub ?_
    filter_upwards [Filter.eventually_ge_atTop (N + 1)] with M hM
    rw [← hbase, ← Finset.sum_Ico_eq_sub _ hM]
    have htele : ∀ K : ℕ,
        ∑ q ∈ Ico (N + 1) (N + 1 + K), (1 : ℝ) / (q : ℝ) ^ 2 ≤
          1 / (N : ℝ) - 1 / ((N + K : ℕ) : ℝ) := by
      intro K
      induction K with
      | zero => simp
      | succ K ihK =>
        have hEq : N + 1 + (K + 1) = (N + 1 + K) + 1 := by omega
        rw [hEq, Finset.sum_Ico_succ_top (by omega)]
        have hterm : (1 : ℝ) / ((N + 1 + K : ℕ) : ℝ) ^ 2 ≤
            1 / ((N + K : ℕ) : ℝ) - 1 / ((N + (K + 1) : ℕ) : ℝ) := by
          have ha : (0 : ℝ) < ((N + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hb : (0 : ℝ) < ((N + 1 + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hc : ((N + (K + 1) : ℕ) : ℝ) = ((N + 1 + K : ℕ) : ℝ) := by
            push_cast; ring
          have hd : ((N + 1 + K : ℕ) : ℝ) = ((N + K : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [hc]
          rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (sq_pos_of_pos hb) (mul_pos ha hb)]
          nlinarith
        linarith
    have hK := htele (M - (N + 1))
    have hMeq : N + 1 + (M - (N + 1)) = M := by omega
    rw [hMeq] at hK
    have hnn : (0 : ℝ) ≤ 1 / ((N + (M - (N + 1)) : ℕ) : ℝ) := by positivity
    linarith

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hexp : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : 0 ≤ Real.exp ((1 : ℝ) / 2) := (Real.exp_pos _).le
    nlinarith
  have h1 := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at h1

private lemma R_bigO_log : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |R x| ≤ C * Real.log x := by
  refine ⟨4, by norm_num, fun x hx => ?_⟩
  set N : ℕ := ⌊x⌋₊
  have hNge2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNge1 : 1 ≤ N := by omega
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxpos : (0 : ℝ) < x := by linarith
  have hS := S_eq_sum_tri x
  have hdiff1 : |(S x : ℝ) - (x ^ 2 / 2) * ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2| ≤
      (x / 2) * ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) := by
    rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : N / q = ⌊x / (q : ℝ)⌋₊ := (Nat.floor_div_natCast x q).symm
    have hm1 : ((N / q : ℕ) : ℝ) ≤ x / (q : ℝ) := by
      rw [hdiv]; exact Nat.floor_le (div_nonneg hxpos.le hqpos.le)
    have hm2 : x / (q : ℝ) < ((N / q : ℕ) : ℝ) + 1 := by
      rw [hdiv]; exact Nat.lt_floor_add_one _
    have hpt := abs_tri_sub_sq_half (x / (q : ℝ)) (div_nonneg hxpos.le hqpos.le) (N / q) hm1 hm2
    have heq1 : (x ^ 2 / 2) * ((1 : ℝ) / (q : ℝ) ^ 2) = (x / (q : ℝ)) ^ 2 / 2 := by ring
    have heq2 : (x / 2) * ((1 : ℝ) / (q : ℝ)) = (x / (q : ℝ)) / 2 := by ring
    rw [heq1, heq2]
    exact hpt
  have htail := zeta_two_tail_bounds N hNge1
  have hdiff2 : |(x ^ 2 / 2) * ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2 -
      Real.pi ^ 2 / 12 * x ^ 2| ≤ x := by
    have heq : (x ^ 2 / 2) * ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2 - Real.pi ^ 2 / 12 * x ^ 2 =
        -((x ^ 2 / 2) * (Real.pi ^ 2 / 6 - ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2)) := by ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) htail.1)]
    have hstep : (x ^ 2 / 2) * (Real.pi ^ 2 / 6 - ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2) ≤
        (x ^ 2 / 2) * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left htail.2 (by positivity)
    have hratio : (x ^ 2 / 2) * (1 / (N : ℝ)) ≤ x := by
      have hxle2N : x ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge1
        linarith
      rw [mul_one_div, div_le_iff₀ hNpos]
      nlinarith
    exact hstep.trans hratio
  have hharm : ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log x :=
    (harmonic_upper N hNge1).trans (by
      have := Real.log_le_log hNpos hNx
      linarith)
  have htot : |(S x : ℝ) - Real.pi ^ 2 / 12 * x ^ 2| ≤ x * (3 / 2 + 1 / 2 * Real.log x) := by
    have htri := abs_sub_le (S x : ℝ) ((x ^ 2 / 2) * ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2)
      (Real.pi ^ 2 / 12 * x ^ 2)
    have hmul : (x / 2) * ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) ≤ (x / 2) * (1 + Real.log x) :=
      mul_le_mul_of_nonneg_left hharm (by positivity)
    linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log x :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hx)
  unfold R
  rw [abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
  nlinarith

private lemma sigma_le_sq (n : ℕ) : ArithmeticFunction.sigma 1 n ≤ n * n := by
  rw [ArithmeticFunction.sigma_one_apply]
  calc ∑ d ∈ n.divisors, d
      ≤ ∑ _d ∈ n.divisors, n := Finset.sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1
    _ = n.divisors.card * n := by simp
    _ ≤ n * n := Nat.mul_le_mul_right n (by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hsub : n.divisors ⊆ Icc 1 n := fun d hd => by
            rw [mem_Icc]
            have hdvd := (Nat.mem_divisors.mp hd).1
            exact ⟨Nat.pos_of_dvd_of_pos hdvd hn, Nat.le_of_dvd hn hdvd⟩
          calc n.divisors.card ≤ (Icc 1 n).card := Finset.card_le_card hsub
            _ = n := by simp)

private lemma R'_bigO_log : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |R' x| ≤ C * Real.log x := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := R_bigO_log
  refine ⟨max (5 * C₀) 400, by positivity, fun x hx => ?_⟩
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log x :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hx)
  by_cases hx8 : 8 ≤ x
  · have hxpos : 0 < x := by linarith
    rw [error_relation x hxpos, abs_neg]
    have h1 := hC₀ x (by linarith)
    have h2 := hC₀ (x / 2) (by linarith)
    have h3 := hC₀ (x / 4) (by linarith)
    have hl2 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
    have hl4 : Real.log (x / 4) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
    have htri : |R x - 3 * R (x / 2) + R (x / 4)| ≤
        |R x| + 3 * |R (x / 2)| + |R (x / 4)| := by
      have hA1 := abs_add_le (R x - 3 * R (x / 2)) (R (x / 4))
      have hA2 := abs_sub (R x) (3 * R (x / 2))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hA2
      linarith
    have hCmax : 5 * C₀ ≤ max (5 * C₀) 400 := le_max_left _ _
    have hlognn : 0 ≤ Real.log x := by linarith
    nlinarith
  · push Not at hx8
    have hxpos : 0 < x := by linarith
    have hfl : ⌊x⌋₊ ≤ 7 := by
      have hlt : ⌊x⌋₊ < 8 := (Nat.floor_lt hxpos.le).mpr (by exact_mod_cast hx8)
      omega
    have hA_bd : |(A x : ℝ)| ≤ 343 := by
      unfold A
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum : ∑ n ∈ Icc 1 ⌊x⌋₊, |(-1 : ℝ) ^ n * (ArithmeticFunction.sigma 1 n : ℝ)| ≤
          ∑ _n ∈ Icc 1 ⌊x⌋₊, (49 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hn7 : n ≤ 7 := le_trans (mem_Icc.mp hn).2 hfl
        have hsq : ArithmeticFunction.sigma 1 n ≤ 49 :=
          (sigma_le_sq n).trans (by nlinarith)
        exact_mod_cast hsq
      refine hsum.trans ?_
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ 7 := by
        have : ⌊x⌋₊ + 1 - 1 ≤ 7 := by omega
        exact_mod_cast this
      nlinarith
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hmain_bd : Real.pi ^ 2 / 48 * x ^ 2 ≤ 22 := by
      have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
      have hx2 : x ^ 2 < 64 := by nlinarith
      nlinarith
    unfold R'
    rw [abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
    have htri : |(A x : ℝ) - Real.pi ^ 2 / 48 * x ^ 2| ≤
        |(A x : ℝ)| + |Real.pi ^ 2 / 48 * x ^ 2| := abs_sub _ _
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi ^ 2 / 48 * x ^ 2)] at htri
    have h400 : (400 : ℝ) ≤ max (5 * C₀) 400 := le_max_right _ _
    have h200 : (200 : ℝ) ≤ max (5 * C₀) 400 * Real.log x := by nlinarith
    nlinarith

/-! ### Part 4: Hardy-Wright sigma(n) = Omega(n log log n) and Greg Martin's jump principle -/

private lemma harmonic_lower (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) ≤ ∑ d ∈ Icc 1 k, (1 : ℝ) / (d : ℝ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [zero_add, Icc_self, sum_singleton, Nat.cast_one, div_one]
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    · rw [sum_Icc_succ_top (by omega)]
      have hih := ih hkpos
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk2pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
          1 / ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hk2pos.ne' hk1pos.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hk2pos hk1pos)
        have hsub : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1pos.ne']; ring
        linarith
      linarith

private lemma factorial_le_pow (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (by omega) k)

private lemma two_pow_le_factorial (k : ℕ) (hk : 4 ≤ k) : 2 ^ k ≤ k.factorial := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 3 < k + 1)) with rfl | hlt
    · norm_num [Nat.factorial]
    · have hk4 : 4 ≤ k := by omega
      have hih := ih hk4
      rw [pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) hih

private lemma sigma_factorial_lower (k : ℕ) (hk : 4 ≤ k) :
    (1 / 2 : ℝ) * (k.factorial : ℝ) * Real.log (Real.log (k.factorial : ℝ)) ≤
      (ArithmeticFunction.sigma 1 k.factorial : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfpos : 0 < k.factorial := Nat.factorial_pos k
  have hfposr : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr hfpos
  have hsub : (Icc 1 k).image (fun d => k.factorial / d) ⊆ k.factorial.divisors := by
    intro m hm
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdk : d ≤ k := (mem_Icc.mp hd).2
    have hdvd : d ∣ k.factorial := Nat.dvd_factorial (by omega) hdk
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hfpos.ne'⟩
  have hinj : Set.InjOn (fun d => k.factorial / d) (Icc 1 k : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 : d₁ ∣ k.factorial := Nat.dvd_factorial (by have := (mem_Icc.mp hd₁).1; omega) (mem_Icc.mp hd₁).2
    have h2 : d₂ ∣ k.factorial := Nat.dvd_factorial (by have := (mem_Icc.mp hd₂).1; omega) (mem_Icc.mp hd₂).2
    have hm1 : d₁ * (k.factorial / d₁) = k.factorial := Nat.mul_div_cancel' h1
    have hm2 : d₂ * (k.factorial / d₂) = k.factorial := Nat.mul_div_cancel' h2
    have hd1pos : 0 < d₁ := by have := (mem_Icc.mp hd₁).1; omega
    have hqpos : 0 < k.factorial / d₁ := Nat.div_pos (Nat.le_of_dvd hfpos h1) hd1pos
    dsimp only at heq
    rw [heq] at hm1 hqpos
    exact Nat.eq_of_mul_eq_mul_right hqpos (hm1.trans hm2.symm)
  have hsig1 : (k.factorial : ℝ) * ∑ d ∈ Icc 1 k, (1 : ℝ) / (d : ℝ) ≤
      (ArithmeticFunction.sigma 1 k.factorial : ℝ) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    have hle : ∑ m ∈ (Icc 1 k).image (fun d => k.factorial / d), (m : ℝ) ≤
        ∑ m ∈ k.factorial.divisors, (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    rw [Finset.sum_image hinj] at hle
    refine le_trans ?_ hle
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdvd : d ∣ k.factorial :=
      Nat.dvd_factorial (by have := (mem_Icc.mp hd).1; omega) (mem_Icc.mp hd).2
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hd).1; omega)
    rw [mul_one_div, Nat.cast_div hdvd hdpos.ne']
  have hlogk : Real.log (k : ℝ) ≤ ∑ d ∈ Icc 1 k, (1 : ℝ) / (d : ℝ) := by
    have h1 := harmonic_lower k (by omega)
    have h2 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hkpos (by push_cast; linarith)
    exact h2.trans h1
  have hloglog : Real.log (Real.log (k.factorial : ℝ)) ≤ 2 * Real.log (k : ℝ) := by
    have hge16 : (16 : ℝ) ≤ (k.factorial : ℝ) := by
      have h16 : 16 ≤ k.factorial := (by norm_num : 16 ≤ 2 ^ 4).trans
        ((Nat.pow_le_pow_right (by norm_num) hk).trans (two_pow_le_factorial k hk))
      exact_mod_cast h16
    have hlogpos : 0 < Real.log (k.factorial : ℝ) :=
      Real.log_pos (by linarith)
    have hfle : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast factorial_le_pow k
    have hl1 : Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by
      have := Real.log_le_log hfposr hfle
      rwa [Real.log_pow] at this
    have hl2 : Real.log (k : ℝ) ≤ (k : ℝ) := by
      have := Real.log_le_sub_one_of_pos hkpos
      linarith
    have hl3 : Real.log (k.factorial : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hl4 := Real.log_le_log hlogpos hl3
    rw [Real.log_pow] at hl4
    push_cast at hl4
    exact hl4
  have h1 : (1 / 2 : ℝ) * (k.factorial : ℝ) * Real.log (Real.log (k.factorial : ℝ)) ≤
      (k.factorial : ℝ) * Real.log (k : ℝ) := by nlinarith
  have h2 : (k.factorial : ℝ) * Real.log (k : ℝ) ≤
      (k.factorial : ℝ) * ∑ d ∈ Icc 1 k, (1 : ℝ) / (d : ℝ) :=
    mul_le_mul_of_nonneg_left hlogk hfposr.le
  exact (h1.trans h2).trans hsig1

private lemma hardy_wright_sigma :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      K * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (ArithmeticFunction.sigma 1 n : ℝ) := by
  refine ⟨1 / 2, by norm_num, fun N => ?_⟩
  set k := max N 4
  have hk4 : 4 ≤ k := le_max_right _ _
  have hNk : N ≤ k := le_max_left _ _
  refine ⟨k.factorial, hNk.trans (Nat.self_le_factorial k), sigma_factorial_lower k hk4⟩

private lemma greg_martin_jump_omega
    (a : ℕ → ℝ) (f g : ℝ → ℝ) (c : ℝ)
    (hc : 0 < c) (hf : Continuous f) (hg : MonotoneOn g (Set.Ici (1 : ℝ)))
    (ha : ∀ X : ℝ, ∃ n : ℕ, X ≤ (n : ℝ) ∧ 1 ≤ n ∧ 0 < g (n : ℝ) ∧ c * g (n : ℝ) ≤ |a n|) :
    ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ (c / 4) * g x ≤ |(∑ k ∈ Icc 1 ⌊x⌋₊, a k) - f x| := by
  intro X
  obtain ⟨n, hnX, hn1, hgn, han⟩ := ha (max X 2 + 1)
  have hcont := Metric.continuousAt_iff.mp (hf.continuousAt (x := (n : ℝ)))
    ((c / 2) * g (n : ℝ)) (by positivity)
  obtain ⟨δ, hδpos, hδ⟩ := hcont
  set η : ℝ := min (1 / 2) (δ / 2)
  have hηpos : 0 < η := lt_min (by norm_num) (by linarith)
  have hηhalf : η ≤ 1 / 2 := min_le_left _ _
  have hηδ : η < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set x₀ : ℝ := (n : ℝ) - η
  set x₁ : ℝ := (n : ℝ)
  have hx₀geX : X ≤ x₀ := by
    have : max X 2 + 1 ≤ (n : ℝ) := hnX
    have : X ≤ max X 2 := le_max_left _ _
    linarith
  have hx₀ge1 : (1 : ℝ) ≤ x₀ := by
    have : max X 2 + 1 ≤ (n : ℝ) := hnX
    have : (2 : ℝ) ≤ max X 2 := le_max_right _ _
    linarith
  have hx₁geX : X ≤ x₁ := le_trans hx₀geX (by linarith)
  have hfl₁ : ⌊x₁⌋₊ = n := Nat.floor_natCast n
  have hfl₀ : ⌊x₀⌋₊ = n - 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor
    · rw [Nat.cast_sub hn1]; push_cast; linarith
    · rw [Nat.cast_sub hn1]; push_cast; linarith
  have hdist : dist x₀ x₁ < δ := by
    rw [Real.dist_eq]
    have : x₀ - x₁ = -η := by ring
    rw [this, abs_neg, abs_of_pos hηpos]
    exact hηδ
  have hfdiff : |f x₀ - f x₁| < (c / 2) * g (n : ℝ) := by
    have h := hδ hdist
    rwa [Real.dist_eq] at h
  have hsumdiff : (∑ k ∈ Icc 1 ⌊x₁⌋₊, a k) - (∑ k ∈ Icc 1 ⌊x₀⌋₊, a k) = a n := by
    rw [hfl₁, hfl₀]
    have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
    conv_lhs => rw [heq]
    rw [sum_Icc_succ_top (by omega)]
    rw [← heq]
    ring
  set F : ℝ → ℝ := fun x => (∑ k ∈ Icc 1 ⌊x⌋₊, a k) - f x
  have hFdiff : F x₁ - F x₀ = a n + (f x₀ - f x₁) := by
    simp only [F]
    linarith [hsumdiff]
  have hsumabs : (c / 2) * g (n : ℝ) ≤ |F x₁| + |F x₀| := by
    have h1 : |a n| - |f x₀ - f x₁| ≤ |F x₁ - F x₀| := by
      rw [hFdiff]
      have := abs_add_le (a n + (f x₀ - f x₁)) (-(f x₀ - f x₁))
      simp only [add_neg_cancel_right, abs_neg] at this
      linarith
    have h2 : |F x₁ - F x₀| ≤ |F x₁| + |F x₀| := abs_sub _ _
    linarith
  by_cases hcase : (c / 4) * g (n : ℝ) ≤ |F x₁|
  · exact ⟨x₁, hx₁geX, hcase⟩
  · refine ⟨x₀, hx₀geX, ?_⟩
    have hgx₀ : g x₀ ≤ g (n : ℝ) :=
      hg (Set.mem_Ici.mpr hx₀ge1) (Set.mem_Ici.mpr (by exact_mod_cast hn1)) (by linarith)
    have h4 : (c / 4) * g (n : ℝ) ≤ |F x₀| := by linarith
    have h5 : (c / 4) * g x₀ ≤ (c / 4) * g (n : ℝ) :=
      mul_le_mul_of_nonneg_left hgx₀ (by positivity)
    exact h5.trans h4

/-! ### Part 5: Omega(log log x) for R and R', plus positive and negative step jumps of R' -/

private lemma S_step (n : ℕ) (hn : 1 ≤ n) :
    (S (n : ℝ) : ℝ) - (S ((n - 1 : ℕ) : ℝ) : ℝ) = (ArithmeticFunction.sigma 1 n : ℝ) := by
  unfold S
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [heq]
  rw [sum_Icc_succ_top (by omega), ← heq]
  push_cast
  ring

private lemma A_step (n : ℕ) (hn : 1 ≤ n) :
    (A (n : ℝ) : ℝ) - (A ((n - 1 : ℕ) : ℝ) : ℝ) =
      (-1 : ℝ) ^ n * (ArithmeticFunction.sigma 1 n : ℝ) := by
  unfold A
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [heq]
  rw [sum_Icc_succ_top (by omega), ← heq]
  push_cast
  ring

private lemma R_step (n : ℕ) (hn : 2 ≤ n) :
    R (n : ℝ) - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R ((n - 1 : ℕ) : ℝ) =
      ((ArithmeticFunction.sigma 1 n : ℝ) - Real.pi ^ 2 / 12 * (2 * (n : ℝ) - 1)) / (n : ℝ) := by
  have hnpos : (n : ℝ) ≠ 0 := by positivity
  have hn1pos : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  unfold R
  have hmul : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
      (((S ((n - 1 : ℕ) : ℝ) : ℝ) - Real.pi ^ 2 / 12 * ((n - 1 : ℕ) : ℝ) ^ 2) / ((n - 1 : ℕ) : ℝ)) =
      ((S ((n - 1 : ℕ) : ℝ) : ℝ) - Real.pi ^ 2 / 12 * ((n - 1 : ℕ) : ℝ) ^ 2) / (n : ℝ) := by
    field_simp [hnpos, hn1pos]
  rw [hmul, ← sub_div, hcast]
  congr 1
  have hSt := S_step n (by omega)
  rw [hcast] at hSt
  linarith

private lemma R'_step (n : ℕ) (hn : 2 ≤ n) :
    R' (n : ℝ) - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R' ((n - 1 : ℕ) : ℝ) =
      ((-1 : ℝ) ^ n * (ArithmeticFunction.sigma 1 n : ℝ) -
        Real.pi ^ 2 / 48 * (2 * (n : ℝ) - 1)) / (n : ℝ) := by
  have hnpos : (n : ℝ) ≠ 0 := by positivity
  have hn1pos : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  unfold R'
  have hmul : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
      (((A ((n - 1 : ℕ) : ℝ) : ℝ) - Real.pi ^ 2 / 48 * ((n - 1 : ℕ) : ℝ) ^ 2) / ((n - 1 : ℕ) : ℝ)) =
      ((A ((n - 1 : ℕ) : ℝ) : ℝ) - Real.pi ^ 2 / 48 * ((n - 1 : ℕ) : ℝ) ^ 2) / (n : ℝ) := by
    field_simp [hnpos, hn1pos]
  rw [hmul, ← sub_div, hcast]
  congr 1
  have hAt := A_step n (by omega)
  rw [hcast] at hAt
  linarith

private lemma log_log_factorial_ge_twelve (k : ℕ) (hk : 1200000 ≤ k) :
    (12 : ℝ) ≤ Real.log (Real.log (k.factorial : ℝ)) := by
  have h2pow : (2 : ℝ) ^ k ≤ (k.factorial : ℝ) := by
    exact_mod_cast two_pow_le_factorial k (by omega)
  have hlog1 : (k : ℝ) / 2 ≤ Real.log (k.factorial : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2pow
    rw [Real.log_pow] at h1
    have h2 := half_le_log_two
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hexp12 : Real.exp 12 ≤ (k : ℝ) / 2 := by
    have he3 : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h12]
    have hpow : (Real.exp 1) ^ 12 ≤ (3 : ℝ) ^ 12 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he3 12
    have h3 : (3 : ℝ) ^ 12 ≤ (1200000 : ℝ) / 2 := by norm_num
    have hkr : (1200000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hle := Real.log_le_log (Real.exp_pos 12) (hexp12.trans hlog1)
  rwa [Real.log_exp] at hle

private lemma R_omega_nat :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      c * Real.log (Real.log (n : ℝ)) ≤ |R (n : ℝ)| := by
  refine ⟨1 / 8, by norm_num, fun N => ?_⟩
  set k := max (N + 2) 1200000
  set n := k.factorial
  have hk4 : 4 ≤ k := by omega
  have hkbig : 1200000 ≤ k := le_max_right _ _
  have hnN : N + 2 ≤ n := (le_max_left _ _).trans (Nat.self_le_factorial k)
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsig := sigma_factorial_lower k hk4
  have hll12 := log_log_factorial_ge_twelve k hkbig
  have hstep := R_step n hn2
  have hpi : Real.pi ^ 2 / 12 * (2 * (n : ℝ) - 1) ≤ 3 * (n : ℝ) := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
    nlinarith
  have hdiff : (1 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      R (n : ℝ) - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R ((n - 1 : ℕ) : ℝ) := by
    rw [hstep, le_div_iff₀ hnpos]
    nlinarith
  have hratio : 0 ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ∧ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one hnpos]
      have : n - 1 ≤ n := Nat.sub_le n 1
      exact_mod_cast this
  have hsumabs : (1 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      |R (n : ℝ)| + |R ((n - 1 : ℕ) : ℝ)| := by
    have h1 : R (n : ℝ) ≤ |R (n : ℝ)| := le_abs_self _
    have h2 : -((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R ((n - 1 : ℕ) : ℝ)) ≤
        |(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R ((n - 1 : ℕ) : ℝ)| := neg_le_abs _
    rw [abs_mul, abs_of_nonneg hratio.1] at h2
    have h3 : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * |R ((n - 1 : ℕ) : ℝ)| ≤ |R ((n - 1 : ℕ) : ℝ)| :=
      mul_le_of_le_one_left (abs_nonneg _) hratio.2
    linarith
  by_cases hcase : (1 / 8 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ |R (n : ℝ)|
  · exact ⟨n, by omega, hcase⟩
  · refine ⟨n - 1, by omega, ?_⟩
    have hmono : Real.log (Real.log ((n - 1 : ℕ) : ℝ)) ≤ Real.log (Real.log (n : ℝ)) := by
      have hn1ge3 : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        have hn4 : 4 ≤ n := hk4.trans (Nat.self_le_factorial k)
        have : 3 ≤ n - 1 := by omega
        exact_mod_cast this
      have hlog1pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : n - 1 ≤ n := Nat.sub_le n 1
        exact_mod_cast this
      exact Real.log_le_log hlog1pos (Real.log_le_log (by linarith) hle)
    linarith

private lemma R'_pos_jump :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      c * Real.log (Real.log (n : ℝ)) ≤
        R' (n : ℝ) - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R' ((n - 1 : ℕ) : ℝ) := by
  refine ⟨1 / 4, by norm_num, fun N => ?_⟩
  set k := max (N + 2) 1200000
  set n := k.factorial
  have hk4 : 4 ≤ k := by omega
  have hkbig : 1200000 ≤ k := le_max_right _ _
  have hnN : N + 2 ≤ n := (le_max_left _ _).trans (Nat.self_le_factorial k)
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have heven : Even n := by
    have hdvd : 2 ∣ k.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    exact even_iff_two_dvd.mpr hdvd
  have hsig := sigma_factorial_lower k hk4
  have hll12 := log_log_factorial_ge_twelve k hkbig
  have hstep := R'_step n hn2
  rw [heven.neg_one_pow, one_mul] at hstep
  have hpi : Real.pi ^ 2 / 48 * (2 * (n : ℝ) - 1) ≤ (n : ℝ) := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
    nlinarith
  refine ⟨n, by omega, hn2, ?_⟩
  rw [hstep, le_div_iff₀ hnpos]
  nlinarith

private lemma R'_omega_nat :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      c * Real.log (Real.log (n : ℝ)) ≤ |R' (n : ℝ)| := by
  obtain ⟨c, hcpos, hjump⟩ := R'_pos_jump
  refine ⟨c / 2, by positivity, fun N => ?_⟩
  obtain ⟨n, hnN, hn2, hbd⟩ := hjump (max N 4 + 1)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : 0 ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ∧ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one hnpos]
      have : n - 1 ≤ n := Nat.sub_le n 1
      exact_mod_cast this
  have hsumabs : c * Real.log (Real.log (n : ℝ)) ≤
      |R' (n : ℝ)| + |R' ((n - 1 : ℕ) : ℝ)| := by
    have h1 : R' (n : ℝ) ≤ |R' (n : ℝ)| := le_abs_self _
    have h2 : -((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R' ((n - 1 : ℕ) : ℝ)) ≤
        |(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R' ((n - 1 : ℕ) : ℝ)| := neg_le_abs _
    rw [abs_mul, abs_of_nonneg hratio.1] at h2
    have h3 : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * |R' ((n - 1 : ℕ) : ℝ)| ≤ |R' ((n - 1 : ℕ) : ℝ)| :=
      mul_le_of_le_one_left (abs_nonneg _) hratio.2
    linarith
  by_cases hcase : (c / 2) * Real.log (Real.log (n : ℝ)) ≤ |R' (n : ℝ)|
  · exact ⟨n, by omega, hcase⟩
  · refine ⟨n - 1, by omega, ?_⟩
    have hmono : Real.log (Real.log ((n - 1 : ℕ) : ℝ)) ≤ Real.log (Real.log (n : ℝ)) := by
      have hn1ge3 : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        have : 3 ≤ n - 1 := by omega
        exact_mod_cast this
      have hlog1pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : n - 1 ≤ n := Nat.sub_le n 1
        exact_mod_cast this
      exact Real.log_le_log hlog1pos (Real.log_le_log (by linarith) hle)
    nlinarith

private lemma omega_real_of_nat (F : ℝ → ℝ)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      c * Real.log (Real.log (n : ℝ)) ≤ |F (n : ℝ)|) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ c * Real.log (Real.log x) ≤ |F x| := by
  obtain ⟨c, hc, hN⟩ := h
  refine ⟨c, hc, fun X => ?_⟩
  obtain ⟨n, hn, hbd⟩ := hN (Nat.ceil X)
  exact ⟨(n : ℝ), (Nat.le_ceil X).trans (by exact_mod_cast hn), hbd⟩

private def oddDoubleFact (k : ℕ) : ℕ := ∏ j ∈ Finset.range k, (2 * j + 1)

private lemma oddDoubleFact_odd (k : ℕ) : Odd (oddDoubleFact k) := by
  induction k with
  | zero => exact ⟨0, by simp [oddDoubleFact]⟩
  | succ k ih =>
    unfold oddDoubleFact at ih ⊢
    rw [Finset.prod_range_succ]
    exact ih.mul ⟨k, by ring⟩

private lemma oddDoubleFact_pos (k : ℕ) : 0 < oddDoubleFact k := by
  rcases oddDoubleFact_odd k with ⟨m, hm⟩
  omega

private lemma le_oddDoubleFact (k : ℕ) : k ≤ oddDoubleFact k := by
  induction k with
  | zero => simp [oddDoubleFact]
  | succ k ih =>
    unfold oddDoubleFact at ih ⊢
    rw [Finset.prod_range_succ]
    have hpos : 1 ≤ ∏ j ∈ Finset.range k, (2 * j + 1) := oddDoubleFact_pos k
    nlinarith

private lemma oddDoubleFact_le_pow (k : ℕ) : oddDoubleFact k ≤ (2 * k) ^ k := by
  unfold oddDoubleFact
  calc ∏ j ∈ Finset.range k, (2 * j + 1)
      ≤ ∏ _j ∈ Finset.range k, (2 * k) := by
        refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => ?_
        have := Finset.mem_range.mp hj
        omega
    _ = (2 * k) ^ k := by simp

private lemma sigma_oddDoubleFact_lower (k : ℕ) (hk : 4 ≤ k) :
    (1 / 6 : ℝ) * (oddDoubleFact k : ℝ) * Real.log (Real.log (oddDoubleFact k : ℝ)) ≤
      (ArithmeticFunction.sigma 1 (oddDoubleFact k) : ℝ) := by
  set n := oddDoubleFact k
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnpos : 0 < n := oddDoubleFact_pos k
  have hnposr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hdvd : ∀ j ∈ Finset.range k, (2 * j + 1) ∣ n := fun j hj =>
    Finset.dvd_prod_of_mem (fun i => 2 * i + 1) hj
  have hsub : (Finset.range k).image (fun j => n / (2 * j + 1)) ⊆ n.divisors := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdvd j hj), hnpos.ne'⟩
  have hinj : Set.InjOn (fun j => n / (2 * j + 1)) (Finset.range k : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := hdvd j₁ hj₁
    have h2 := hdvd j₂ hj₂
    have hm1 : (2 * j₁ + 1) * (n / (2 * j₁ + 1)) = n := Nat.mul_div_cancel' h1
    have hm2 : (2 * j₂ + 1) * (n / (2 * j₂ + 1)) = n := Nat.mul_div_cancel' h2
    have hqpos : 0 < n / (2 * j₁ + 1) := Nat.div_pos (Nat.le_of_dvd hnpos h1) (by omega)
    dsimp only at heq
    rw [heq] at hm1 hqpos
    have heq2 : 2 * j₁ + 1 = 2 * j₂ + 1 := Nat.eq_of_mul_eq_mul_right hqpos (hm1.trans hm2.symm)
    omega
  have hsig1 : (n : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
      (ArithmeticFunction.sigma 1 n : ℝ) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    have hle : ∑ m ∈ (Finset.range k).image (fun j => n / (2 * j + 1)), (m : ℝ) ≤
        ∑ m ∈ n.divisors, (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    rw [Finset.sum_image hinj] at hle
    refine le_trans ?_ hle
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hpos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_one_div, Nat.cast_div (hdvd j hj) hpos.ne']
  have hoddharm : (1 / 2 : ℝ) * Real.log (k : ℝ) ≤
      ∑ j ∈ Finset.range k, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
    have h1 : (1 / 2 : ℝ) * ∑ d ∈ Icc 1 k, (1 : ℝ) / (d : ℝ) ≤
        ∑ j ∈ Finset.range k, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      have hbi : ∑ d ∈ Icc 1 k, (1 / 2 : ℝ) * (1 / (d : ℝ)) =
          ∑ j ∈ Finset.range k, (1 / 2 : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_nbij (fun d => d - 1) ?_ ?_ ?_ ?_
        · intro d hd; rw [Finset.mem_range]; have := mem_Icc.mp hd; omega
        · intro d₁ hd₁ d₂ hd₂ h; dsimp only at h; have := mem_Icc.mp hd₁; have := mem_Icc.mp hd₂; omega
        · intro j hj
          refine ⟨j + 1, mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, ?_⟩
          dsimp only; omega
        · intro d hd
          have h1d : 1 ≤ d := (mem_Icc.mp hd).1
          congr 2
          exact_mod_cast (Nat.sub_add_cancel h1d).symm
      rw [hbi]
      refine Finset.sum_le_sum fun j _ => ?_
      have hpos1 : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos2 : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) := by positivity
      have hle : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hstep : 1 / (2 * ((j + 1 : ℕ) : ℝ)) ≤ 1 / ((2 * j + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hpos1 hle
      have hrew : (1 / 2 : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) = 1 / (2 * ((j + 1 : ℕ) : ℝ)) := by ring
      linarith
    have h2 : Real.log (k : ℝ) ≤ ∑ d ∈ Icc 1 k, (1 : ℝ) / (d : ℝ) :=
      (Real.log_le_log hkpos (by push_cast; linarith)).trans (harmonic_lower k (by omega))
    linarith
  have hloglog : Real.log (Real.log (n : ℝ)) ≤ 3 * Real.log (k : ℝ) := by
    have hge105 : 105 ≤ n := by
      have hsub4 : Finset.range 4 ⊆ Finset.range k := Finset.range_mono hk
      have hprod : ∏ j ∈ Finset.range 4, (2 * j + 1) ≤ n := by
        unfold n oddDoubleFact
        exact Finset.prod_le_prod_of_subset_of_one_le' hsub4 fun j _ _ => by omega
      have hval : ∏ j ∈ Finset.range 4, (2 * j + 1) = 105 := by decide
      omega
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hnle : (n : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ k := by exact_mod_cast oddDoubleFact_le_pow k
    have hl1 : Real.log (n : ℝ) ≤ (k : ℝ) * Real.log (2 * (k : ℝ)) := by
      have h := Real.log_le_log hnposr hnle
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hl2 : Real.log (2 * (k : ℝ)) ≤ 2 * (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ))
      linarith
    have hk4r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2k2 : 2 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
      have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have hl3 : Real.log (n : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
    have hl4 := Real.log_le_log hlogpos hl3
    rw [Real.log_pow] at hl4
    push_cast at hl4
    exact hl4
  have h1 : (1 / 6 : ℝ) * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      (n : ℝ) * ((1 / 2 : ℝ) * Real.log (k : ℝ)) := by nlinarith
  have h2 : (n : ℝ) * ((1 / 2 : ℝ) * Real.log (k : ℝ)) ≤
      (n : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hoddharm hnposr.le
  exact (h1.trans h2).trans hsig1

private lemma R'_neg_jump :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      R' (n : ℝ) - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * R' ((n - 1 : ℕ) : ℝ) ≤
        -(c * Real.log (Real.log (n : ℝ))) := by
  refine ⟨1 / 6, by norm_num, fun N => ?_⟩
  set k := max N 4
  set n := oddDoubleFact k
  have hk4 : 4 ≤ k := le_max_right _ _
  have hnN : N ≤ n := (le_max_left _ _).trans (le_oddDoubleFact k)
  have hn2 : 2 ≤ n := le_trans (by omega : 2 ≤ k) (le_oddDoubleFact k)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hodd : Odd n := oddDoubleFact_odd k
  have hsig := sigma_oddDoubleFact_lower k hk4
  have hstep := R'_step n hn2
  rw [hodd.neg_one_pow] at hstep
  have hpinn : 0 ≤ Real.pi ^ 2 / 48 * (2 * (n : ℝ) - 1) := by
    have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have : 0 ≤ Real.pi ^ 2 / 48 := by positivity
    nlinarith
  refine ⟨n, hnN, hn2, ?_⟩
  rw [hstep, div_le_iff₀ hnpos]
  nlinarith

theorem main_proved : type_of% @OMA.S_mo_343671_c2.main := by
  refine ⟨parent_identity, error_relation, ⟨R_bigO_log, R'_bigO_log⟩,
    ⟨hardy_wright_sigma, greg_martin_jump_omega⟩,
    ⟨R_omega_nat, R'_omega_nat, omega_real_of_nat R R_omega_nat,
      omega_real_of_nat R' R'_omega_nat, R'_pos_jump, R'_neg_jump⟩⟩

end OMA.S_mo_343671_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_343671_c2.main :=
  OMA.S_mo_343671_c2_Proof.main_proved
