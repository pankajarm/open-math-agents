import OMAStatements.S_oeis_a341724_c2
import Mathlib

/-! Proof of `OMA.S_oeis_a341724_c2.main`.
Conjunct (i) is proved by the merged proof of oeis-a341724 on upstream main, copied below with its
namespace renamed and its final theorem turned into `parent_main`: the shorter proof by @holoiii
(PR #139924) of the proof by @Volkopat (PR #28634). Its own header comment follows unchanged. -/

/-! Shortening of the proof by @Volkopat (PR #28634).
Use the binomial cofactor identity directly, avoiding the separate valuation-of-a-difference lemma. -/

namespace OMA.P_oeis_a341724_c2

open OMA.S_oeis_a341724_c2

private lemma M_succ (m : ℕ) :
    M (m + 1) = 2 * ∑ j ∈ (Finset.range (m + 2)).filter Odd, (m + 1).choose j * M (m + 1 - j) := by
  rw [M]
  congr 1
  exact Finset.sum_attach _ (fun j => (m + 1).choose j * M (m + 1 - j))

private lemma M_pos : ∀ n : ℕ, 0 < M n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [M]
    | succ m =>
      rw [M_succ]
      have hmem : 1 ∈ (Finset.range (m + 2)).filter Odd := by
        simp [Odd]
      have hterm : 0 < (m + 1).choose 1 * M (m + 1 - 1) := by
        have h1 : 0 < (m + 1).choose 1 := by simp
        have h2 : 0 < M m := ih m (by omega)
        simpa using Nat.mul_pos h1 h2
      have hsum : 0 < ∑ j ∈ (Finset.range (m + 2)).filter Odd,
          (m + 1).choose j * M (m + 1 - j) :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, hmem, hterm⟩
      omega

private lemma padicValNat_choose_of_odd {n j : ℕ} (hj : Odd j) (hjn : j ≤ n) :
    padicValNat 2 n ≤ padicValNat 2 (n.choose j) := by
  have hjpos : 0 < j := by obtain ⟨t, rfl⟩ := hj; omega
  have hnpos : 0 < n := lt_of_lt_of_le hjpos hjn
  have hmul : j * n.choose j = n * (n - 1).choose (j - 1) := by
    have := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
    have h1 : n - 1 + 1 = n := by omega
    have h2 : j - 1 + 1 = j := by omega
    rw [h1, h2] at this
    linarith
  have hch_ne : n.choose j ≠ 0 := (Nat.choose_pos hjn).ne'
  have hch'_ne : (n - 1).choose (j - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hj_odd : ¬ (2 ∣ j) := by
    obtain ⟨t, rfl⟩ := hj; omega
  have hvj : padicValNat 2 j = 0 := padicValNat.eq_zero_of_not_dvd hj_odd
  have h1 := congr_arg (padicValNat 2) hmul
  rw [padicValNat.mul hjpos.ne' hch_ne, padicValNat.mul hnpos.ne' hch'_ne, hvj, zero_add] at h1
  omega

private lemma padicValNat_M_ge : ∀ n : ℕ, 0 < n → padicValNat 2 n + 1 ≤ padicValNat 2 (M n) := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    rw [M_succ]
    set S := ∑ j ∈ (Finset.range (m + 2)).filter Odd, (m + 1).choose j * M (m + 1 - j)
    have hSpos : 0 < S := by
      have hmem : 1 ∈ (Finset.range (m + 2)).filter Odd := by simp [Odd]
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, hmem, ?_⟩
      simpa using Nat.mul_pos (by simp : 0 < (m + 1).choose 1) (M_pos m)
    have hpow_dvd : 2 ^ padicValNat 2 (m + 1) ∣ S := by
      refine Finset.dvd_sum (fun j hj => ?_)
      obtain ⟨hjr, hjodd⟩ := Finset.mem_filter.mp hj
      have hjn : j ≤ m + 1 := by rw [Finset.mem_range] at hjr; omega
      have hval : padicValNat 2 (m + 1) ≤ padicValNat 2 ((m + 1).choose j) :=
        padicValNat_choose_of_odd hjodd hjn
      have hch_ne : (m + 1).choose j ≠ 0 := (Nat.choose_pos hjn).ne'
      have hd1 : 2 ^ padicValNat 2 ((m + 1).choose j) ∣ (m + 1).choose j :=
        pow_padicValNat_dvd
      have hd2 : 2 ^ padicValNat 2 (m + 1) ∣ 2 ^ padicValNat 2 ((m + 1).choose j) :=
        Nat.pow_dvd_pow 2 hval
      exact dvd_mul_of_dvd_left (hd2.trans hd1) _
    have h2S : 2 ^ (padicValNat 2 (m + 1) + 1) ∣ 2 * S := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 hpow_dvd
    exact (padicValNat_dvd_iff_le (by omega : 2 * S ≠ 0)).mp h2S

theorem parent_main :
    (∀ p k : ℕ, p.Prime → 0 < k → k < p → (p : ℤ) ∣ T p k) ∧
    (∀ m k : ℕ, k < 2 ^ m → ((2 ^ m : ℕ) : ℤ) ∣ T (2 ^ m) k) := by
  constructor
  · intro p k hp hk0 hkp
    unfold T
    have hd : p ∣ p.choose k := hp.dvd_choose_self hk0.ne' hkp
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _) _
  · intro m k hkm
    unfold T
    refine dvd_mul_of_dvd_right ?_ _
    norm_cast
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
      have hpos : 0 < 2 ^ m := by positivity
      have hval := padicValNat_M_ge (2 ^ m) hpos
      rw [padicValNat.prime_pow] at hval
      exact (padicValNat_dvd_iff_le (M_pos (2 ^ m)).ne').mpr (by omega)
    · have hM := padicValNat_M_ge (2 ^ m - k) (by omega)
      have hch_ne : (2 ^ m).choose k ≠ 0 := (Nat.choose_pos hkm.le).ne'
      have hM_ne : M (2 ^ m - k) ≠ 0 := (M_pos _).ne'
      have hmul := Nat.choose_mul_succ_eq (2 ^ m - 1) k
      have hn : 2 ^ m - 1 + 1 = 2 ^ m := by have := Nat.one_le_two_pow (n := m); omega
      rw [hn] at hmul
      have hv := congrArg (padicValNat 2) hmul
      rw [padicValNat.mul (Nat.choose_pos (by omega)).ne' (by positivity),
        padicValNat.mul hch_ne (by omega), padicValNat.prime_pow] at hv
      apply (padicValNat_dvd_iff_le (mul_ne_zero hch_ne hM_ne)).mpr
      rw [padicValNat.mul hch_ne hM_ne]
      omega

/-! ### (ii) and (iii): the rows of `T` are Ledin's polynomials `P_2` -/

open Polynomial

/-- Row `n` of `T` as a polynomial over `ℚ`. -/
noncomputable def P (n : ℕ) : ℚ[X] := ∑ k ∈ Finset.range (n + 1), C ((T n k : ℚ)) * X ^ k

/-- Row `n` of `T` evaluated at an integer. -/
def Q (n : ℕ) (y : ℤ) : ℤ := ∑ k ∈ Finset.range (n + 1), T n k * y ^ k

lemma T_succ_succ (n k : ℕ) : (T (n + 1) (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n : ℚ) + 1) * T n k := by
  unfold T
  rw [Nat.add_sub_add_right]
  have h := Nat.add_one_mul_choose_eq n k
  have h' : ((n + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n : ℚ) + 1) * (n.choose k : ℚ) := by
    exact_mod_cast h.symm
  push_cast
  linear_combination ((-1 : ℚ) ^ (n - k) * (M (n - k) : ℚ)) * h'

lemma T_gt {n k : ℕ} (h : n < k) : T n k = 0 := by
  simp [T, Nat.choose_eq_zero_of_lt h]

lemma P_eval (n : ℕ) (x : ℚ) : (P n).eval x = ∑ k ∈ Finset.range (n + 1), (T n k : ℚ) * x ^ k := by
  simp [P, eval_finsetSum]

lemma deriv_P (n : ℕ) : derivative (P (n + 1)) = C ((n : ℚ) + 1) * P n := by
  unfold P
  rw [derivative_sum, Finset.sum_range_succ', Finset.mul_sum]
  simp only [derivative_C_mul_X_pow]
  have hk : ∀ k ∈ Finset.range (n + 1),
      C ((T (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) * X ^ (k + 1 - 1) =
        C ((n : ℚ) + 1) * (C (T n k : ℚ) * X ^ k) := by
    intro k _
    rw [Nat.add_sub_cancel, ← mul_assoc, ← C_mul]
    congr 2
    push_cast
    exact T_succ_succ n k
  rw [Finset.sum_congr rfl hk]
  simp

/-- `D n = P_n(X) + P_n(X + 1) - P_n(X - 1) - X^n`. -/
noncomputable def D (n : ℕ) : ℚ[X] :=
  P n + (P n).comp (X + C 1) - (P n).comp (X - C 1) - X ^ n

lemma deriv_D (n : ℕ) : derivative (D (n + 1)) = C ((n : ℚ) + 1) * D n := by
  unfold D
  simp only [derivative_add, derivative_sub, derivative_comp, deriv_P, derivative_X_pow,
    derivative_X, derivative_C, mul_comp, C_comp]
  simp
  ring

lemma T_zero_right (n : ℕ) : T n 0 = (-1 : ℤ) ^ n * (M n : ℤ) := by
  simp [T]

lemma term_odd (n k : ℕ) (hk : k ≤ n) :
    (T n k : ℚ) * (1 - (-1) ^ k) =
      -(-1 : ℚ) ^ n * (if Odd k then 2 * ((n.choose k : ℚ) * (M (n - k) : ℚ)) else 0) := by
  have hp : (-1 : ℚ) ^ (n - k) * (-1) ^ k = (-1) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rcases Nat.even_or_odd k with he | ho
  · rw [if_neg (Nat.not_odd_iff_even.mpr he), he.neg_one_pow]
    ring
  · rw [if_pos ho, ho.neg_one_pow] at *
    unfold T
    push_cast
    linear_combination (-2 * ((n.choose k : ℚ) * (M (n - k) : ℚ))) * hp

lemma D_eval_zero (n : ℕ) : (D n).eval 0 = 0 := by
  cases n with
  | zero => simp [D, P, T, M]
  | succ m =>
    simp only [D, eval_sub, eval_add, eval_comp, eval_X, eval_C, eval_pow, P_eval]
    have h0 : ∑ k ∈ Finset.range (m + 1 + 1), (T (m + 1) k : ℚ) * (0 : ℚ) ^ k =
        (T (m + 1) 0 : ℚ) := by
      rw [Finset.sum_range_succ']
      simp
    have hodd : ∑ k ∈ Finset.range (m + 1 + 1), (T (m + 1) k : ℚ) * (0 + 1) ^ k -
        ∑ k ∈ Finset.range (m + 1 + 1), (T (m + 1) k : ℚ) * (0 - 1) ^ k =
        -(-1 : ℚ) ^ (m + 1) * (M (m + 1) : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      have : ∀ k ∈ Finset.range (m + 1 + 1),
          (T (m + 1) k : ℚ) * (0 + 1) ^ k - (T (m + 1) k : ℚ) * (0 - 1) ^ k =
          -(-1 : ℚ) ^ (m + 1) *
            (if Odd k then 2 * (((m + 1).choose k : ℚ) * (M (m + 1 - k) : ℚ)) else 0) := by
        intro k hk
        rw [← term_odd _ _ (by rw [Finset.mem_range] at hk; omega)]
        ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum,
        M_succ]
      push_cast
      ring
    rw [h0, T_zero_right]
    push_cast
    linear_combination hodd

lemma D_eq_zero : ∀ n, D n = 0
  | 0 => by simp [D, P, T, M]
  | n + 1 => by
    have hd : derivative (D (n + 1)) = 0 := by rw [deriv_D, D_eq_zero n, mul_zero]
    rw [eq_C_of_derivative_eq_zero hd, coeff_zero_eq_eval_zero, D_eval_zero, C_0]

lemma key (n : ℕ) (y : ℤ) : Q n (y + 1) + Q n (y + 2) - Q n y = (y + 1) ^ n := by
  have h := congrArg (eval ((y : ℚ) + 1)) (D_eq_zero n)
  simp only [D, eval_sub, eval_add, eval_comp, eval_X, eval_C, eval_pow, P_eval, eval_zero] at h
  have e1 : (y : ℚ) + 1 + 1 = ((y + 2 : ℤ) : ℚ) := by push_cast; ring
  have e2 : (y : ℚ) + 1 - 1 = ((y : ℤ) : ℚ) := by ring
  have e3 : (y : ℚ) + 1 = ((y + 1 : ℤ) : ℚ) := by push_cast; ring
  rw [e1, e2, e3] at h
  have : ((Q n (y + 1) + Q n (y + 2) - Q n y : ℤ) : ℚ) = (((y + 1) ^ n : ℤ) : ℚ) := by
    simp only [Q]
    push_cast at h ⊢
    linear_combination h
  exact_mod_cast this

lemma Q_zero (n : ℕ) : Q n 0 = T n 0 := by
  unfold Q
  rw [Finset.sum_range_succ']
  simp

lemma fib_sum (n N : ℕ) : ∑ j ∈ Finset.range (N + 1), (j : ℤ) ^ n * (Nat.fib j : ℤ) =
    Q n ((N : ℤ) + 1) * (Nat.fib N : ℤ) + Q n (N : ℤ) * (Nat.fib (N + 1) : ℤ) - T n 0 := by
  induction N with
  | zero => simp [Q_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hk := key n (N : ℤ)
    have hf : Nat.fib (N + 1 + 1) = Nat.fib N + Nat.fib (N + 1) := Nat.fib_add_two
    rw [hf]
    have e : ((N + 1 : ℕ) : ℤ) + 1 = (N : ℤ) + 2 := by push_cast; ring
    rw [e]
    push_cast
    linear_combination (-(Nat.fib (N + 1) : ℤ)) * hk

/-! ### uniqueness -/

lemma fib_lower (N : ℕ) : ((3 : ℝ) / 2) ^ N ≤ 2 * (Nat.fib (N + 1) : ℝ) := by
  have : ∀ N : ℕ, ((3 : ℝ) / 2) ^ N ≤ 2 * (Nat.fib (N + 1) : ℝ) ∧
      ((3 : ℝ) / 2) ^ (N + 1) ≤ 2 * (Nat.fib (N + 2) : ℝ) := by
    intro N
    induction N with
    | zero => norm_num [Nat.fib_add_two]
    | succ N ih =>
      refine ⟨ih.2, ?_⟩
      have hf : Nat.fib (N + 1 + 2) = Nat.fib (N + 1) + Nat.fib (N + 2) := Nat.fib_add_two
      rw [hf]
      push_cast
      have e1 : ((3 : ℝ) / 2) ^ (N + 1 + 1) = ((3 : ℝ) / 2) ^ N * (9 / 4) := by ring
      have e2 : ((3 : ℝ) / 2) ^ (N + 1) = ((3 : ℝ) / 2) ^ N * (3 / 2) := by ring
      have hp : 0 ≤ ((3 : ℝ) / 2) ^ N := by positivity
      rw [e1]
      rw [e2] at ih
      linarith [ih.1, ih.2]
  exact (this N).1

lemma poly_bound (U : ℤ[X]) : ∃ S : ℤ, 0 ≤ S ∧ ∀ N : ℕ, 1 ≤ N →
    |U.eval (N : ℤ)| ≤ S * (N : ℤ) ^ U.natDegree := by
  refine ⟨∑ i ∈ Finset.range (U.natDegree + 1), |U.coeff i|,
    Finset.sum_nonneg (fun i _ => abs_nonneg _), fun N hN => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℤ) ≤ N)]
  have hi' : i ≤ U.natDegree := by rw [Finset.mem_range] at hi; omega
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN' hi') (abs_nonneg _)

lemma growth (U : ℤ[X]) : ∃ N0 : ℕ, ∀ N ≥ N0, |U.eval (N : ℤ)| < (Nat.fib (N + 1) : ℤ) := by
  obtain ⟨S, hS0, hS⟩ := poly_bound U
  have ht := tendsto_pow_const_div_const_pow_of_one_lt U.natDegree (r := 3 / 2) (by norm_num)
  have hS1 : (0 : ℝ) < 2 * ((S : ℝ) + 1) := by
    have : (0 : ℝ) ≤ S := by exact_mod_cast hS0
    linarith
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * ((S : ℝ) + 1)) by positivity))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N1 1, fun N hN => ?_⟩
  have h1 := hN1 N (le_of_max_le_left hN)
  have hb := hS N (le_of_max_le_right hN)
  have hf := fib_lower N
  have hpos : 0 < ((3 : ℝ) / 2) ^ N := by positivity
  have h2 := (div_lt_iff₀ hpos).mp h1
  set t : ℝ := (N : ℝ) ^ U.natDegree with ht_def
  have ht0 : 0 ≤ t := by positivity
  have hkey : 2 * ((S : ℝ) + 1) * t < ((3 : ℝ) / 2) ^ N := by
    calc 2 * ((S : ℝ) + 1) * t < 2 * ((S : ℝ) + 1) * (1 / (2 * ((S : ℝ) + 1)) * ((3 : ℝ) / 2) ^ N) :=
          mul_lt_mul_of_pos_left h2 hS1
      _ = ((3 : ℝ) / 2) ^ N := by field_simp
  have hb' : ((|U.eval (N : ℤ)| : ℤ) : ℝ) ≤ ((S * (N : ℤ) ^ U.natDegree : ℤ) : ℝ) :=
    Int.cast_le.mpr hb
  have hreal : ((|U.eval (N : ℤ)| : ℤ) : ℝ) < ((Nat.fib (N + 1) : ℤ) : ℝ) := by
    have e : ((S * (N : ℤ) ^ U.natDegree : ℤ) : ℝ) = (S : ℝ) * t := by
      rw [ht_def]; push_cast; ring
    rw [e] at hb'
    have : ((Nat.fib (N + 1) : ℤ) : ℝ) = (Nat.fib (N + 1) : ℝ) := by push_cast; ring
    rw [this]
    nlinarith
  exact Int.cast_lt.mp hreal

lemma zero_of_eventually (p : ℤ[X]) (N0 : ℕ) (hp : ∀ N ≥ N0, p.eval (N : ℤ) = 0) : p = 0 := by
  apply eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((N0 + k : ℕ) : ℤ)) ?_ ?_
  · intro a b hab
    simp only [Nat.cast_inj] at hab
    omega
  · intro k
    simp only [Set.mem_ofPred_eq, IsRoot.def]
    exact hp _ (by omega)

lemma homog (U V : ℤ[X])
    (h : ∀ N : ℕ, U.eval (N : ℤ) * (Nat.fib N : ℤ) + V.eval (N : ℤ) * (Nat.fib (N + 1) : ℤ) = 0) :
    U = 0 ∧ V = 0 := by
  obtain ⟨N0, hN0⟩ := growth U
  have hU : U = 0 := by
    refine zero_of_eventually U N0 (fun N hN => ?_)
    have hd : (Nat.fib (N + 1) : ℤ) ∣ U.eval (N : ℤ) * (Nat.fib N : ℤ) :=
      ⟨-(V.eval (N : ℤ)), by linear_combination h N⟩
    have hc : IsCoprime (Nat.fib (N + 1) : ℤ) (Nat.fib N : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.fib_coprime_fib_succ N).symm
    exact Int.eq_zero_of_abs_lt_dvd (hc.dvd_of_dvd_mul_right hd) (hN0 N hN)
  refine ⟨hU, zero_of_eventually V 0 (fun N _ => ?_)⟩
  have h1 := h N
  rw [hU, eval_zero, zero_mul, zero_add] at h1
  have hf : (Nat.fib (N + 1) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos N)).ne'
  exact (mul_eq_zero.mp h1).resolve_right hf

lemma coeff_comp_X_add_C (B : ℤ[X]) (a : ℤ) :
    (B.comp (X + C a)).coeff B.natDegree = B.leadingCoeff := by
  have hq : (X + C a).natDegree = 1 := natDegree_X_add_C a
  have hdeg : (B.comp (X + C a)).natDegree = B.natDegree := by rw [natDegree_comp, hq, mul_one]
  rw [← hdeg]
  change leadingCoeff _ = _
  rw [leadingCoeff_comp (by rw [hq]; norm_num), leadingCoeff_X_add_C, one_pow, mul_one]

lemma shift_inj (B : ℤ[X]) (h : B.comp (X + C 2) + B.comp (X + C 1) - B = 0) : B = 0 := by
  by_contra hB
  have := congrArg (fun p => p.coeff B.natDegree) h
  simp only [coeff_add, coeff_sub, coeff_comp_X_add_C, coeff_zero, coeff_natDegree] at this
  have hl : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB
  apply hl
  linarith

lemma unique (n : ℕ) (P₁ P₂ : ℤ[X]) (c : ℤ)
    (h : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), (j : ℤ) ^ n * (Nat.fib j : ℤ) =
      P₁.eval (N : ℤ) * (Nat.fib N : ℤ) + P₂.eval (N : ℤ) * (Nat.fib (N + 1) : ℤ) + c) :
    ∀ k : ℕ, P₂.coeff k = T n k := by
  set Z : ℤ[X] := ∑ k ∈ Finset.range (n + 1), C (T n k) * X ^ k with hZdef
  have hZ : ∀ y : ℤ, Z.eval y = Q n y := by
    intro y; simp [Z, eval_finsetSum, Q]
  set A : ℤ[X] := P₁ - Z.comp (X + C 1) with hA
  set B : ℤ[X] := P₂ - Z with hB
  have hg : ∀ N : ℕ, A.eval (N : ℤ) * (Nat.fib N : ℤ) + B.eval (N : ℤ) * (Nat.fib (N + 1) : ℤ) =
      -(c + T n 0) := by
    intro N
    have h1 := h N
    have h2 := fib_sum n N
    simp only [A, B, eval_sub, eval_comp, eval_add, eval_X, eval_C, hZ]
    linear_combination h2 - h1
  have hh : ∀ N : ℕ, (B.comp (X + C 1) - A).eval (N : ℤ) * (Nat.fib N : ℤ) +
      (A.comp (X + C 1) + B.comp (X + C 1) - B).eval (N : ℤ) * (Nat.fib (N + 1) : ℤ) = 0 := by
    intro N
    have a := hg N
    have b := hg (N + 1)
    have hf : Nat.fib (N + 1 + 1) = Nat.fib N + Nat.fib (N + 1) := Nat.fib_add_two
    rw [hf] at b
    push_cast at b
    simp only [eval_sub, eval_add, eval_comp, eval_X, eval_C]
    linear_combination b - a
  obtain ⟨hU, hV⟩ := homog _ _ hh
  have hA' : B.comp (X + C 1) = A := sub_eq_zero.mp hU
  have hq : (X + C 1 : ℤ[X]).comp (X + C 1) = X + C 2 := by
    simp only [add_comp, X_comp, C_comp]
    rw [add_assoc, ← C_add]
    norm_num
  have hE : B.comp (X + C 2) + B.comp (X + C 1) - B = 0 := by
    rw [← hA', comp_assoc, hq] at hV
    exact hV
  have hB0 := shift_inj B hE
  have hP : P₂ = Z := sub_eq_zero.mp (hB ▸ hB0)
  intro k
  rw [hP, hZdef, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    exact (T_gt (by omega)).symm


end OMA.P_oeis_a341724_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a341724_c2.main :=
  ⟨OMA.P_oeis_a341724_c2.parent_main, fun n N => OMA.P_oeis_a341724_c2.fib_sum n N,
    fun n P₁ P₂ c h => OMA.P_oeis_a341724_c2.unique n P₁ P₂ c h⟩
