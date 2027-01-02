import OMAStatements.S_oeis_a393173_c2
import Mathlib

/-!
# Proof of `oeis-a393173-c2`

Credit: `@pankajarm`; extending the parent statement and proof of `oeis-a393173` by `@Volkopat`
(PR 21405, PR 26685), `@matteson` (PR 128779), `@keeperxy` (PR 250413), and `@StarrySky123123`
(PR 404580).

Modulo `4`, `n^2` depends only on the parity of `n` (`0` for even `n`, `1` for odd `n`), so the
defining condition forces `B = A mod 4 ∈ (ZMod 4)⟦X⟧` to satisfy `[X^n] B⁻¹ = 0` for all even
`n ≥ 2` and `[X^n] (B - X)⁻¹ = 0` for all odd `n ≥ 1`. Hence `(B - X)⁻¹` is an even series, so
`B = H(X^2) + X` for a unique `H ∈ (ZMod 4)⟦X⟧` with `H(0) = 1`. Taking the even part of
`B⁻¹ = (H(X^2) - X) * (H(X^2)^2 - X^2)⁻¹` forces `H^2 - H - X = 0`, which uniquely identifies
`H = 1 + ∑_{m ≥ 1} (-1)^(m - 1) * catalan (m - 1) * X^m` in `(ZMod 4)⟦X⟧`. Finally, Kummer's
theorem gives `v_2(catalan (m - 1)) = popcount(m) - 1`, settling both conjectures at once.
-/

namespace OMA_A393173_C2

open PowerSeries

private abbrev S4 := PowerSeries (ZMod 4)

private lemma natCast_sq_zmod4 (n : ℕ) :
    ((n ^ 2 : ℕ) : ZMod 4) = ((n % 2 : ℕ) : ZMod 4) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    have h2 : (2 * k) % 2 = 0 := by omega
    rw [h1, h2, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul, Nat.cast_zero]
  · have h1 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    rw [h1, h2, Nat.cast_add, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide,
      zero_mul, zero_add]

private lemma expand2_X : expand (R := ZMod 4) 2 (by decide) X = X ^ 2 := by
  ext n
  rw [coeff_expand, coeff_X_pow]
  by_cases h : n = 2
  · subst h; simp
  · by_cases hd : 2 ∣ n
    · rw [if_pos hd, if_neg h, coeff_X, if_neg (by omega)]
    · rw [if_neg hd, if_neg h]

private lemma coeff_two_mul_X_mul_expand2 (Q : S4) (m : ℕ) :
    coeff (2 * m) (X * expand (R := ZMod 4) 2 (by decide) Q) = 0 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, mul_comm X _, coeff_succ_mul_X, coeff_expand,
      if_neg (by omega)]

private noncomputable def H0 : S4 :=
  1 + X * mk fun r => (-1 : ZMod 4) ^ r * (catalan r : ZMod 4)

private lemma H0_constantCoeff : constantCoeff H0 = 1 := by
  simp [H0]

private lemma H0_coeff_succ (r : ℕ) :
    coeff (r + 1) H0 = (-1 : ZMod 4) ^ r * (catalan r : ZMod 4) := by
  rw [H0, map_add, coeff_one, if_neg (Nat.succ_ne_zero r), zero_add, mul_comm,
    coeff_succ_mul_X, coeff_mk]

private lemma H0_sq_eq : H0 ^ 2 - H0 - X = 0 := by
  let C : S4 := mk fun r => (-1 : ZMod 4) ^ r * (catalan r : ZMod 4)
  have hK : X * C + (X * C) ^ 2 = X := by
    ext n
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero =>
        rw [map_add, coeff_X, if_pos rfl, mul_comm X C, coeff_succ_mul_X,
          show (C * X) ^ 2 = (C * C * X) * X by ring, coeff_succ_mul_X, coeff_zero_mul_X,
          add_zero, coeff_mk]
        simp [catalan_zero]
      | succ r =>
        rw [map_add, coeff_X, if_neg (by omega),
          mul_comm X C, coeff_succ_mul_X,
          show (C * X) ^ 2 = (C * C) * X ^ 2 by ring,
          show r + 1 + 1 = (r + 1) + 1 by rfl,
          sq, ← mul_assoc, coeff_succ_mul_X, coeff_succ_mul_X, coeff_mul,
          coeff_mk, catalan_succ']
        have hsum :
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, coeff p.1 C * coeff p.2 C =
              (-1 : ZMod 4) ^ r *
                ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
                  catalan p.1 * catalan p.2 : ℕ) : ZMod 4) := by
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp' : p.1 + p.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          simp only [C, coeff_mk, Nat.cast_mul]
          rw [← hp', pow_add]
          ring
        rw [hsum, pow_succ]
        ring
  have hH0 : H0 = 1 + X * C := rfl
  rw [hH0]
  linear_combination hK

private lemma B_eq_expand2_H0_add_X (A : PowerSeries ℤ)
    (h0 : constantCoeff A = 1)
    (hz : ∀ n : ℕ, 1 ≤ n →
      coeff n (Ring.inverse (A - ((n ^ 2 : ℕ) : PowerSeries ℤ) * X)) = 0) :
    PowerSeries.map (Int.castRingHom (ZMod 4)) A =
      expand (R := ZMod 4) 2 (by decide) H0 + X := by
  let f := PowerSeries.map (Int.castRingHom (ZMod 4))
  let B : S4 := f A
  let I (n : ℕ) : S4 := f (Ring.inverse (A - ((n ^ 2 : ℕ) : PowerSeries ℤ) * X))
  have hB0 : constantCoeff B = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, h0, map_one]
  have hinv (n : ℕ) : (B - ((n % 2 : ℕ) : S4) * X) * I n = 1 := by
    have hunit : IsUnit (A - ((n ^ 2 : ℕ) : PowerSeries ℤ) * X) :=
      isUnit_iff_constantCoeff.mpr (by simp [h0])
    have he := congrArg f (Ring.mul_inverse_cancel _ hunit)
    have hsq : ((n ^ 2 : ℕ) : S4) = ((n % 2 : ℕ) : S4) := by
      rw [← map_natCast (C (R := ZMod 4)), ← map_natCast (C (R := ZMod 4)), natCast_sq_zmod4]
    rw [map_mul, map_sub, map_mul, map_natCast, hsq, map_one, show f X = X by simp [f]] at he
    exact he
  have hU : B * I 0 = 1 := by simpa using hinv 0
  have hV : (B - X) * I 1 = 1 := by simpa using hinv 1
  have hzero (n : ℕ) (hn : 1 ≤ n) : coeff n (I (n % 2)) = 0 := by
    have he : I (n % 2) = I n := by
      have h1 := hinv (n % 2)
      rw [Nat.mod_mod] at h1
      linear_combination I n * h1 - I (n % 2) * hinv n
    rw [he, coeff_map, hz n hn, map_zero]
  let W : S4 := mk fun m => coeff (2 * m) (I 1)
  have hW_exp : expand (R := ZMod 4) 2 (by decide) W = I 1 := by
    ext n
    rw [coeff_expand]
    by_cases hd : 2 ∣ n
    · rw [if_pos hd, coeff_mk, Nat.mul_div_cancel' hd]
    · rw [if_neg hd]
      have hodd : n % 2 = 1 := by omega
      have h1 := hzero n (by omega)
      rw [hodd] at h1
      exact h1.symm
  have hV0 : constantCoeff (I 1) = 1 := by
    have h1 := congrArg constantCoeff hV
    simp [hB0] at h1
    exact h1
  have hW0 : constantCoeff W = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, mul_zero,
      coeff_zero_eq_constantCoeff, hV0]
  have hWunit : IsUnit W := isUnit_iff_constantCoeff.mpr (by rw [hW0]; exact isUnit_one)
  let H : S4 := Ring.inverse W
  have hHW : H * W = 1 := Ring.inverse_mul_cancel W hWunit
  have hH0_cc : constantCoeff H = 1 := by
    have h1 := congrArg constantCoeff hHW
    simp [hW0] at h1
    exact h1
  have hB_eq : B = expand (R := ZMod 4) 2 (by decide) H + X := by
    have h1 : expand (R := ZMod 4) 2 (by decide) H * I 1 = 1 := by
      rw [← hW_exp, ← map_mul, hHW, map_one]
    have h2 : B - X = expand (R := ZMod 4) 2 (by decide) H := by
      linear_combination expand (R := ZMod 4) 2 (by decide) H * hV - (B - X) * h1
    linear_combination h2
  have hQunit : IsUnit (H ^ 2 - X) :=
    isUnit_iff_constantCoeff.mpr (by simp [hH0_cc])
  let Q : S4 := Ring.inverse (H ^ 2 - X)
  have hHQ : (H ^ 2 - X) * Q = 1 := Ring.mul_inverse_cancel _ hQunit
  have hU_eq :
      I 0 = expand (R := ZMod 4) 2 (by decide) (H * Q) -
        X * expand (R := ZMod 4) 2 (by decide) Q := by
    have hprod :
        B * (expand (R := ZMod 4) 2 (by decide) (H * Q) -
          X * expand (R := ZMod 4) 2 (by decide) Q) = 1 := by
      have hexp :
          (expand (R := ZMod 4) 2 (by decide) H ^ 2 - X ^ 2) *
            expand (R := ZMod 4) 2 (by decide) Q = 1 := by
        rw [← expand2_X, ← map_pow, ← map_sub, ← map_mul, hHQ, map_one]
      rw [hB_eq, map_mul]
      linear_combination hexp
    linear_combination (expand (R := ZMod 4) 2 (by decide) (H * Q) -
      X * expand (R := ZMod 4) 2 (by decide) Q) * hU - I 0 * hprod
  have hU0 : constantCoeff (I 0) = 1 := by
    have h1 := congrArg constantCoeff hU
    simp [hB0] at h1
    exact h1
  have hHQ_one : H * Q = 1 := by
    ext m
    have h1 := congrArg (coeff (2 * m)) hU_eq
    rw [map_sub, coeff_expand, if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by decide),
      coeff_two_mul_X_mul_expand2, sub_zero] at h1
    rw [← h1, coeff_one]
    cases m with
    | zero =>
      simp [coeff_zero_eq_constantCoeff, hU0]
    | succ k =>
      have h2 := hzero (2 * (k + 1)) (by omega)
      rw [show (2 * (k + 1)) % 2 = 0 by omega] at h2
      simpa using h2
  have hH_sq : H ^ 2 - H - X = 0 := by
    have h1 : H = H ^ 2 - X := by
      linear_combination (H ^ 2 - X) * hHQ_one - H * hHQ
    linear_combination -h1
  have hH_eq : H = H0 := by
    have hdiff : (H - H0) * (H + H0 - 1) = 0 := by
      linear_combination hH_sq - H0_sq_eq
    have hu : IsUnit (H + H0 - 1) :=
      isUnit_iff_constantCoeff.mpr (by simp [hH0_cc, H0_constantCoeff])
    have hsub : H - H0 = 0 := hu.mul_left_eq_zero.mp hdiff
    exact sub_eq_zero.mp hsub
  exact hB_eq.trans (by rw [hH_eq])

private lemma digits2_sum_two_mul (n : ℕ) : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  cases n with
  | zero => simp
  | succ k =>
    have h1 : 2 * (k + 1) = 0 + 2 * (k + 1) := by omega
    rw [h1, Nat.digits_add 2 (by decide) 0 (k + 1) (by decide) (Or.inr (Nat.succ_ne_zero k))]
    simp

private lemma digits2_sum_two_mul_add_one (n : ℕ) :
    (Nat.digits 2 (2 * n + 1)).sum = (Nat.digits 2 n).sum + 1 := by
  have h1 : 2 * n + 1 = 1 + 2 * n := by omega
  rw [h1, Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))]
  simp [add_comm]

private lemma digits2_sum_pred (m : ℕ) (hm : 1 ≤ m) :
    (Nat.digits 2 (m - 1)).sum + 1 = (Nat.digits 2 m).sum + padicValNat 2 m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      rw [h1, digits2_sum_two_mul_add_one, digits2_sum_two_mul,
        padicValNat.mul (by decide) (by omega), padicValNat.self (by decide)]
      have hih := ih k (by omega) hk
      omega
    · have h1 : 2 * k + 1 - 1 = 2 * k := by omega
      rw [h1, digits2_sum_two_mul, digits2_sum_two_mul_add_one,
        padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

private lemma padicValNat_catalan (m : ℕ) (hm : 1 ≤ m) :
    padicValNat 2 (catalan (m - 1)) + 1 = (Nat.digits 2 m).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hcat_pos : 0 < catalan r := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.div_pos
      (Nat.le_of_dvd (Nat.centralBinom_pos r) (Nat.succ_dvd_centralBinom r))
      (Nat.succ_pos r)
  have hmul : (r + 1) * catalan r = (2 * r).choose r := by
    rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom r),
      Nat.centralBinom_eq_two_mul_choose]
  have hkummer := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := r) (n := r)
  have h2r : r + r = 2 * r := by omega
  rw [h2r, digits2_sum_two_mul] at hkummer
  have hval_binom : padicValNat 2 ((2 * r).choose r) = (Nat.digits 2 r).sum := by
    omega
  have hval_mul :
      padicValNat 2 ((r + 1) * catalan r) =
        padicValNat 2 (r + 1) + padicValNat 2 (catalan r) :=
    padicValNat.mul (Nat.succ_ne_zero r) (Nat.ne_of_gt hcat_pos)
  rw [hmul, hval_binom] at hval_mul
  have hpred := digits2_sum_pred (r + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hpred
  omega

private lemma digits2_sum_eq_zero_iff (n : ℕ) : (Nat.digits 2 n).sum = 0 ↔ n = 0 := by
  induction n using Nat.evenOddRec with
  | h0 => simp
  | h_even k ih =>
    rw [digits2_sum_two_mul, ih]
    omega
  | h_odd k _ =>
    rw [digits2_sum_two_mul_add_one]
    omega

private lemma digits2_sum_eq_one_iff (m : ℕ) :
    (Nat.digits 2 m).sum = 1 ↔ ∃ k : ℕ, m = 2 ^ k := by
  induction m using Nat.evenOddRec with
  | h0 =>
    simp only [Nat.digits_zero, List.sum_nil, zero_ne_one, false_iff, not_exists]
    intro k hk
    exact absurd hk.symm (by positivity)
  | h_even q ih =>
    rw [digits2_sum_two_mul, ih]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, by rw [pow_succ, mul_comm]⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k => rw [pow_succ, mul_comm] at hk; exact ⟨k, by omega⟩
  | h_odd q _ =>
    rw [digits2_sum_two_mul_add_one]
    constructor
    · intro h
      have hq : q = 0 := (digits2_sum_eq_zero_iff q).mp (by omega)
      subst hq
      exact ⟨0, rfl⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        have hq : q = 0 := by omega
        subst hq; simp
      | succ k =>
        rw [pow_succ] at hk
        omega

private lemma digits2_sum_eq_two_iff (m : ℕ) :
    (Nat.digits 2 m).sum = 2 ↔ ∃ i j : ℕ, i < j ∧ m = 2 ^ i + 2 ^ j := by
  induction m using Nat.evenOddRec with
  | h0 =>
    simp only [Nat.digits_zero, List.sum_nil, OfNat.zero_ne_ofNat, false_iff, not_exists, not_and]
    intro i j _ h
    have : 0 < 2 ^ i := by positivity
    have : 0 < 2 ^ j := by positivity
    omega
  | h_even q ih =>
    rw [digits2_sum_two_mul, ih]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨i + 1, j + 1, by omega, by rw [pow_succ, pow_succ]; ring⟩
    · rintro ⟨i, j, hij, h⟩
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          rw [pow_zero, pow_succ] at h
          omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [pow_succ, pow_succ] at h
          exact ⟨i, j, by omega, by omega⟩
  | h_odd q _ =>
    rw [digits2_sum_two_mul_add_one]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (digits2_sum_eq_one_iff q).mp (by omega)
      exact ⟨0, k + 1, by omega, by rw [pow_zero, pow_succ, hk]; ring⟩
    · rintro ⟨i, j, hij, h⟩
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          rw [pow_zero, pow_succ] at h
          have hq : q = 2 ^ j := by omega
          have hsum := (digits2_sum_eq_one_iff q).mpr ⟨j, hq⟩
          omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [pow_succ, pow_succ] at h
          omega

private lemma odd_iff_zmod4 (x : ℤ) : Odd x ↔ (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by
  have hdiv : x = 4 * (x / 4) + x % 4 := by omega
  have hlo : 0 ≤ x % 4 := Int.emod_nonneg x (by decide)
  have hhi : x % 4 < 4 := Int.emod_lt_of_pos x (by decide)
  generalize hr : x % 4 = r at hdiv hlo hhi
  rw [hdiv]
  have hodd : Odd (4 * (x / 4) + r) ↔ Odd r := by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k - 2 * (x / 4), by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k + 2 * (x / 4), by omega⟩
  rw [hodd]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, zero_add]
  interval_cases r <;> decide

private lemma emod4_eq_two_iff_zmod4 (x : ℤ) : x % 4 = 2 ↔ (x : ZMod 4) = 2 := by
  have hdiv : x = 4 * (x / 4) + x % 4 := by omega
  have hlo : 0 ≤ x % 4 := Int.emod_nonneg x (by decide)
  have hhi : x % 4 < 4 := Int.emod_lt_of_pos x (by decide)
  generalize hr : x % 4 = r at hdiv hlo hhi ⊢
  rw [hdiv]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, zero_add]
  interval_cases r <;> decide

private lemma neg_one_pow_mul_odd_zmod4 (r : ℕ) (c : ℕ) :
    (((-1 : ZMod 4) ^ r * (c : ZMod 4) = 1 ∨ (-1 : ZMod 4) ^ r * (c : ZMod 4) = 3) ↔ ¬ 2 ∣ c) := by
  have hneg : (-1 : ZMod 4) ^ r = 1 ∨ (-1 : ZMod 4) ^ r = 3 := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, pow_mul, show (-1 : ZMod 4) ^ 2 = 1 by decide, one_pow]
    · right; rw [pow_succ, pow_mul, show (-1 : ZMod 4) ^ 2 = 1 by decide, one_pow, one_mul]; decide
  have hdiv : c = 4 * (c / 4) + c % 4 := by omega
  have hhi : c % 4 < 4 := Nat.mod_lt c (by decide)
  have hdvd : 2 ∣ c ↔ 2 ∣ c % 4 := by omega
  generalize hs : c % 4 = s at hdiv hhi hdvd
  rw [hdvd, hdiv]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, zero_add]
  rcases hneg with hr | hr <;> rw [hr] <;> interval_cases s <;> decide

private lemma neg_one_pow_mul_eq_two_zmod4 (r : ℕ) (c : ℕ) :
    (-1 : ZMod 4) ^ r * (c : ZMod 4) = 2 ↔ (2 ∣ c ∧ ¬ 4 ∣ c) := by
  have hneg : (-1 : ZMod 4) ^ r = 1 ∨ (-1 : ZMod 4) ^ r = 3 := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, pow_mul, show (-1 : ZMod 4) ^ 2 = 1 by decide, one_pow]
    · right; rw [pow_succ, pow_mul, show (-1 : ZMod 4) ^ 2 = 1 by decide, one_pow, one_mul]; decide
  have hdiv : c = 4 * (c / 4) + c % 4 := by omega
  have hhi : c % 4 < 4 := Nat.mod_lt c (by decide)
  have hdvd2 : 2 ∣ c ↔ 2 ∣ c % 4 := by omega
  have hdvd4 : 4 ∣ c ↔ 4 ∣ c % 4 := by omega
  generalize hs : c % 4 = s at hdiv hhi hdvd2 hdvd4
  rw [hdvd2, hdvd4, hdiv]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, zero_add]
  rcases hneg with hr | hr <;> rw [hr] <;> interval_cases s <;> decide

private lemma not_two_dvd_iff_padicValNat_zero {c : ℕ} (hc : c ≠ 0) :
    ¬ 2 ∣ c ↔ padicValNat 2 c = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : 2 ∣ c ↔ 1 ≤ padicValNat 2 c := by
    simpa using padicValNat_dvd_iff_le (p := 2) (n := 1) hc
  omega

private lemma two_dvd_not_four_dvd_iff_padicValNat_one {c : ℕ} (hc : c ≠ 0) :
    (2 ∣ c ∧ ¬ 4 ∣ c) ↔ padicValNat 2 c = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : 2 ∣ c ↔ 1 ≤ padicValNat 2 c := by
    simpa using padicValNat_dvd_iff_le (p := 2) (n := 1) hc
  have h2 : 4 ∣ c ↔ 2 ≤ padicValNat 2 c := by
    simpa [show (4 : ℕ) = 2 ^ 2 by decide] using padicValNat_dvd_iff_le (p := 2) (n := 2) hc
  omega

end OMA_A393173_C2

theorem OMA.solution : type_of% @OMA.S_oeis_a393173_c2.main := by
  open PowerSeries OMA_A393173_C2 in
  intro A h0 hz
  have hB := B_eq_expand2_H0_add_X A h0 hz
  have hcoeff : ∀ n : ℕ, ((coeff n A : ℤ) : ZMod 4) =
      coeff n (expand (R := ZMod 4) 2 (by decide) H0 + X) := fun n => by
    have := congrArg (coeff n) hB
    simpa [coeff_map] using this
  constructor
  · intro n hn
    rw [odd_iff_zmod4, hcoeff n, map_add, coeff_expand, coeff_X]
    by_cases h1 : n = 1
    · subst h1
      simp only [show ¬ 2 ∣ 1 by decide, ↓reduceIte, zero_add, true_or, true_iff]
      exact ⟨0, rfl⟩
    · rw [if_neg h1, add_zero]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 1 ≤ m := by omega
        rw [if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by decide)]
        obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        rw [H0_coeff_succ, neg_one_pow_mul_odd_zmod4]
        have hcat_ne : catalan r ≠ 0 := by
          rw [catalan_eq_centralBinom_div]
          exact Nat.ne_of_gt (Nat.div_pos
            (Nat.le_of_dvd (Nat.centralBinom_pos r) (Nat.succ_dvd_centralBinom r))
            (Nat.succ_pos r))
        rw [not_two_dvd_iff_padicValNat_zero hcat_ne]
        have hval := padicValNat_catalan (r + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hval
        rw [show padicValNat 2 (catalan r) = 0 ↔ (Nat.digits 2 (r + 1)).sum = 1 by omega,
          digits2_sum_eq_one_iff]
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [hk, pow_succ, mul_comm]⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k => rw [pow_succ, mul_comm] at hk; exact ⟨k, by omega⟩
      · rw [if_neg (by omega)]
        constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k => rw [pow_succ] at hk; omega
  · intro n
    rw [emod4_eq_two_iff_zmod4, hcoeff n, map_add, coeff_expand, coeff_X]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by decide), if_neg (by omega),
        add_zero]
      cases m with
      | zero =>
        rw [coeff_zero_eq_constantCoeff, H0_constantCoeff]
        constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨m, hm, i, j, _, hij⟩
          have : 0 < 2 ^ i := by positivity
          have : 0 < 2 ^ j := by positivity
          omega
      | succ r =>
        rw [H0_coeff_succ, neg_one_pow_mul_eq_two_zmod4]
        have hcat_ne : catalan r ≠ 0 := by
          rw [catalan_eq_centralBinom_div]
          exact Nat.ne_of_gt (Nat.div_pos
            (Nat.le_of_dvd (Nat.centralBinom_pos r) (Nat.succ_dvd_centralBinom r))
            (Nat.succ_pos r))
        rw [two_dvd_not_four_dvd_iff_padicValNat_one hcat_ne]
        have hval := padicValNat_catalan (r + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hval
        rw [show padicValNat 2 (catalan r) = 1 ↔ (Nat.digits 2 (r + 1)).sum = 2 by omega,
          digits2_sum_eq_two_iff]
        constructor
        · intro h; exact ⟨r + 1, rfl, h⟩
        · rintro ⟨m', hm', h⟩
          have : m' = r + 1 := by omega
          subst this
          exact h
    · rw [if_neg (by omega), zero_add]
      constructor
      · intro h
        by_cases h1 : 2 * m + 1 = 1
        · rw [if_pos h1] at h; exact absurd h (by decide)
        · rw [if_neg h1] at h; exact absurd h (by decide)
      · rintro ⟨m', hm', _⟩
        omega
