import OMAStatements.S_oeis_a290003_c2
import Mathlib

-- Proof of the A290003 edition (oeis-a290003-c2).
-- Part (i): `parent_main` is reused unchanged (apart from the namespace and the theorem's name)
-- from @justusklocke-cloud's merged proof of oeis-a290003 (PR #9959), which has no header comment.
-- Part (ii): the coefficient of x^N in (x - x^n)^n, for n >= 0 by the binomial theorem and for
-- n = -(d+1) by (x - x^(-(d+1)))^(-(d+1)) = (-1)^(d+1) x^((d+1)^2) / (1 - x^(d+2))^(d+1), with
-- 1/(1 - x^(d+2))^(d+1) the expansion by d+2 of Mathlib's series of 1/(1 - x)^(d+1); the
-- nonzero terms are matched with the divisors of N - 1 in Bala's formula.
-- Part (iii): the divisors of p^2 are 1, p and p^2.

namespace A290003c2Proof

open OMA.S_oeis_a290003_c2 PowerSeries

theorem parent_main : ∀ p : ℕ, p.Prime → 3 < p → a (p + 1) = 1 := by
  intro p hp _
  simp (disch := omega) [a, term, firstChoose, Nat.choose_eq_zero_of_lt, hp.ne_zero]

lemma xL_eq : xL = ((X : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  rw [HahnSeries.ofPowerSeries_X]; rfl

noncomputable def P (k : ℕ) : ℚ⟦X⟧ := (X - X ^ k) ^ k

lemma gfTerm_nat (k : ℕ) : gfTerm k = ((P k : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  simp only [gfTerm, P, zpow_natCast, xL_eq, PowerSeries.coe_pow, PowerSeries.coe_sub]

lemma coeff_P (k M : ℕ) : coeff M (P k) = ∑ j ∈ Finset.range (k + 1),
    if k * j + (k - j) = M then (-1 : ℚ) ^ j * (k.choose j : ℚ) else 0 := by
  rw [P, sub_eq_neg_add, add_pow, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : (-X ^ k : ℚ⟦X⟧) ^ j * X ^ (k - j) * (k.choose j : ℚ⟦X⟧)
      = C ((-1 : ℚ) ^ j * (k.choose j : ℚ)) * X ^ (k * j + (k - j)) := by
    rw [neg_pow, ← pow_mul, pow_add, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [this, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

noncomputable def E (d : ℕ) : ℚ⟦X⟧ := expand (d + 2) (by omega) (mk fun n ↦ ((d + n).choose d : ℚ))
noncomputable def Q (d : ℕ) : ℚ⟦X⟧ := (-1) ^ (d + 1) * X ^ ((d + 1) ^ 2) * E d

lemma E_mul (d : ℕ) : E d * (1 - X ^ (d + 2)) ^ (d + 1) = 1 := by
  have h := mk_add_choose_mul_one_sub_pow_eq_one (S := ℚ) (d := d)
  have := congrArg (expand (d + 2) (by omega)) h
  rw [map_mul, map_pow, map_sub, map_one, expand_X] at this
  exact this

lemma xL_ne : xL ≠ 0 := by simp [xL]

lemma gfTerm_neg (d : ℕ) : gfTerm (Int.negSucc d) = ((Q d : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  set y : LaurentSeries ℚ := xL - xL ^ (-((d + 1 : ℕ) : ℤ)) with hy
  have hneg : Int.negSucc d = -((d + 1 : ℕ) : ℤ) := rfl
  have hyx : y * xL ^ (d + 1) = xL ^ (d + 2) - 1 := by
    rw [hy, zpow_neg, zpow_natCast, sub_mul, inv_mul_cancel₀ (pow_ne_zero _ xL_ne)]
    ring
  have key : ((Q d : ℚ⟦X⟧) : LaurentSeries ℚ) * y ^ (d + 1) = 1 := by
    have hE := congrArg (fun f : ℚ⟦X⟧ => (f : LaurentSeries ℚ)) (E_mul d)
    simp only [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_sub, PowerSeries.coe_one,
      ← xL_eq] at hE
    simp only [Q, PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_neg,
      PowerSeries.coe_one, ← xL_eq]
    calc ((-1) ^ (d + 1) * xL ^ ((d + 1) ^ 2) * ((E d : ℚ⟦X⟧) : LaurentSeries ℚ)) * y ^ (d + 1)
        = (-1) ^ (d + 1) * ((E d : ℚ⟦X⟧) : LaurentSeries ℚ) * (y * xL ^ (d + 1)) ^ (d + 1) := by
          ring_nf
      _ = ((E d : ℚ⟦X⟧) : LaurentSeries ℚ) * (1 - xL ^ (d + 2)) ^ (d + 1) := by
          have h1 : ((-1 : LaurentSeries ℚ)) ^ (d + 1) * (-1) ^ (d + 1) = 1 := by
            rw [← mul_pow]; simp
          rw [hyx, show (xL ^ (d + 2) - 1) = -(1 - xL ^ (d + 2)) by ring, neg_pow (1 - xL ^ (d + 2))]
          linear_combination (((E d : ℚ⟦X⟧) : LaurentSeries ℚ) * (1 - xL ^ (d + 2)) ^ (d + 1)) * h1
      _ = 1 := hE
  rw [gfTerm, hneg, ← hy, zpow_neg, zpow_natCast]
  exact (eq_inv_of_mul_eq_one_left key).symm

lemma coeff_Q (d M : ℕ) : coeff M (Q d) =
    if (d + 1) ^ 2 ≤ M ∧ (d + 2) ∣ (M - (d + 1) ^ 2) then
      (-1 : ℚ) ^ (d + 1) * ((d + (M - (d + 1) ^ 2) / (d + 2)).choose d : ℚ) else 0 := by
  have hC : ((-1 : ℚ⟦X⟧) ^ (d + 1)) = C ((-1 : ℚ) ^ (d + 1)) := by simp
  rw [Q, hC, mul_assoc, coeff_C_mul, coeff_X_pow_mul', E, coeff_expand, coeff_mk]
  by_cases h1 : (d + 1) ^ 2 ≤ M <;> by_cases h2 : (d + 2) ∣ (M - (d + 1) ^ 2) <;> simp [h1, h2]

lemma coeff_P_eq_zero (k M : ℕ) (h : M < k) : coeff M (P k) = 0 := by
  rw [coeff_P]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [if_neg]
  have : j ≤ k * j := Nat.le_mul_of_pos_left j (by omega)
  omega

lemma coeff_Q_eq_zero (d M : ℕ) (h : M < (d + 1) ^ 2) : coeff M (Q d) = 0 := by
  rw [coeff_Q, if_neg]
  rintro ⟨h1, -⟩
  omega

lemma divisors_sum (n L : ℕ) (hn : 0 < n) (hL : n ≤ L) (g : ℕ → ℚ) :
    ∑ e ∈ n.divisors, g e = ∑ j ∈ Finset.range L, if (j + 1) ∣ n then g (j + 1) else 0 := by
  rw [← Finset.sum_filter]
  have : n.divisors = ((Finset.range L).filter (fun j => (j + 1) ∣ n)).map
      ⟨(· + 1), add_left_injective 1⟩ := by
    ext e
    simp only [Nat.mem_divisors, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨he, -⟩
      have := Nat.le_of_dvd hn he
      have : 0 < e := Nat.pos_of_dvd_of_pos he hn
      exact ⟨e - 1, ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩, by omega⟩
    · rintro ⟨j, ⟨-, hj⟩, rfl⟩
      exact ⟨hj, by omega⟩
  rw [this, Finset.sum_map]
  rfl

lemma pos_inner (M j : ℕ) (hM : 2 ≤ M) :
    (∑ k ∈ Finset.range (M + 1),
      if k * j + (k - j) = M then (-1 : ℚ) ^ j * (k.choose j : ℚ) else 0) =
    if (j + 1) ∣ (M - 1) then (-1 : ℚ) ^ j * (((M - 1) / (j + 1) + 1).choose j : ℚ) else 0 := by
  have key : ∀ k' : ℕ, j ≤ k' + 1 → ((k' + 1) * j + (k' + 1 - j) = M ↔ M - 1 = (j + 1) * k') := by
    intro k' hj
    have e1 : (k' + 1) * j = k' * j + j := by ring
    have e2 : (j + 1) * k' = k' * j + k' := by ring
    omega
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    have hq' : (M - 1) / (j + 1) = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [hq']
    have hqM : q + 1 ≤ M := by
      have : q ≤ (j + 1) * q := Nat.le_mul_of_pos_left q (by omega)
      omega
    rw [Finset.sum_eq_single_of_mem (q + 1) (by simp; omega)]
    · by_cases hj : j ≤ q + 1
      · rw [if_pos ((key q hj).2 hq)]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · intro k _ hk
      by_cases hj : j ≤ k
      · rw [if_neg]
        intro h
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · subst h0; simp at h; omega
          · omega⟩
        have := (key k' hj).1 h
        rw [hq] at this
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < j + 1) this
        omega
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hj : j ≤ k
    · rw [if_neg]
      intro h
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · subst h0; simp at h; omega
          · omega⟩
      exact hd ⟨k', (key k' hj).1 h⟩
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma pos_sum (M : ℕ) (hM : 2 ≤ M) :
    ∑ k ∈ Finset.range (M + 1), coeff M (P k) =
      ∑ e ∈ (M - 1).divisors, (-1 : ℚ) ^ (e - 1) * (((M + e - 1) / e).choose (e - 1) : ℚ) := by
  have h1 : ∀ k ∈ Finset.range (M + 1), coeff M (P k) = ∑ j ∈ Finset.range (M + 1),
      if k * j + (k - j) = M then (-1 : ℚ) ^ j * (k.choose j : ℚ) else 0 := by
    intro k hk
    rw [coeff_P]
    refine Finset.sum_subset (by intro j; simp at hk ⊢; omega) fun j _ hj => ?_
    simp at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm,
    Finset.sum_congr rfl fun j _ => pos_inner M j hM, divisors_sum (M - 1) (M + 1) (by omega) (by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · have : (M + (j + 1) - 1) / (j + 1) = (M - 1) / (j + 1) + 1 := by
      rw [show M + (j + 1) - 1 = (M - 1) + (j + 1) by omega, Nat.add_div_right _ (by omega)]
    rw [this]; simp
  · rfl

lemma neg_sum (M : ℕ) (hM : 2 ≤ M) :
    ∑ d ∈ Finset.range M, coeff M (Q d) =
      ∑ e ∈ (M - 1).divisors, (-1 : ℚ) ^ (e - 1) *
        ((if 2 ≤ e then ((M - 1) / e).choose (e - 2) else 0 : ℕ) : ℚ) := by
  rw [divisors_sum (M - 1) M (by omega) (by omega)]
  obtain ⟨L, rfl⟩ : ∃ L, M = L + 1 := ⟨M - 1, by omega⟩
  rw [Finset.sum_range_succ, coeff_Q_eq_zero L (L + 1) (by nlinarith), add_zero,
    Finset.sum_range_succ']
  simp only [show L + 1 - 1 = L by omega, show ¬ (2 ≤ 0 + 1) by omega, if_false, Nat.cast_zero,
    mul_zero, ite_self, add_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_Q, if_pos (by omega : 2 ≤ d + 1 + 1), show d + 1 + 1 = d + 2 by omega,
    show d + 2 - 2 = d by omega, show d + 2 - 1 = d + 1 by omega]
  by_cases h1 : (d + 1) ^ 2 ≤ L + 1
  · obtain ⟨r, hr⟩ : ∃ r, L + 1 = (d + 1) ^ 2 + r := ⟨L + 1 - (d + 1) ^ 2, by omega⟩
    have hL : L = r + (d + 2) * d := by
      have : (d + 1) ^ 2 = (d + 2) * d + 1 := by ring
      omega
    have hrr : L + 1 - (d + 1) ^ 2 = r := by omega
    have hdiv : (d + 2) ∣ L ↔ (d + 2) ∣ r := by
      rw [hL, Nat.dvd_add_left (Dvd.intro d rfl)]
    have hq : L / (d + 2) = r / (d + 2) + d := by
      rw [hL, Nat.add_mul_div_left _ _ (by omega)]
    rw [hrr]
    simp only [h1, true_and, hdiv, hq]
    rw [Nat.add_comm d (r / (d + 2))]
  · rw [if_neg (fun h => h1 h.1)]
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt]
      · simp
      · rw [Nat.div_lt_iff_lt_mul (by omega)]
        nlinarith
    · rfl

lemma sum_eq_a (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), coeff M (P k) + ∑ d ∈ Finset.range M, coeff M (Q d) = (a M : ℚ) := by
  rcases Nat.lt_or_ge M 2 with hM | hM
  · interval_cases M
    · simp [a, P]
    · simp [a, Finset.sum_range_succ, coeff_P, coeff_Q]
  · rw [pos_sum M hM, neg_sum M hM, ← Finset.sum_add_distrib, a, if_neg (by omega),
      if_neg (by omega)]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [term, firstChoose]
    push_cast
    ring

lemma gfTerm_coeff_nat (n : ℤ) (M : ℕ) :
    (gfTerm n).coeff (M : ℤ) = (Int.rec (fun k => coeff M (P k)) (fun d => coeff M (Q d)) n : ℚ) := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, gfTerm_nat, HahnSeries.ofPowerSeries_apply_coeff]; rfl
  | negSucc d => rw [gfTerm_neg, HahnSeries.ofPowerSeries_apply_coeff]

lemma gf_nat (M : ℕ) : (Function.support fun n : ℤ => (gfTerm n).coeff (M : ℤ)).Finite ∧
    HasSum (fun n : ℤ => (gfTerm n).coeff (M : ℤ)) (a M : ℚ) := by
  have hf : (fun n : ℤ => (gfTerm n).coeff (M : ℤ)) =
      Int.rec (fun k => coeff M (P k)) (fun d => coeff M (Q d)) := by
    funext n; exact gfTerm_coeff_nat n M
  rw [hf]
  constructor
  · refine (Set.finite_Icc (-(M : ℤ)) M).subset fun n hn => ?_
    simp only [Function.mem_support] at hn
    cases n with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast] at hn ⊢
      refine ⟨by omega, ?_⟩
      by_contra h
      exact hn (coeff_P_eq_zero k M (by omega))
    | negSucc d =>
      refine ⟨?_, by omega⟩
      by_contra h
      exact hn (coeff_Q_eq_zero d M (by rw [Int.negSucc_eq] at h; nlinarith))
  · rw [← sum_eq_a M]
    refine HasSum.int_rec ?_ ?_
    · exact hasSum_sum_of_ne_finset_zero fun k hk =>
        coeff_P_eq_zero k M (by simp at hk; omega)
    · exact hasSum_sum_of_ne_finset_zero fun d hd =>
        coeff_Q_eq_zero d M (by simp at hd; nlinarith)

lemma gf_all (N : ℤ) : (Function.support fun n : ℤ => (gfTerm n).coeff N).Finite ∧
      HasSum (fun n : ℤ => (gfTerm n).coeff N) (if N < 0 then 0 else (a N.toNat : ℚ)) := by
  rcases lt_or_ge N 0 with hN | hN
  · have h0 : (fun n : ℤ => (gfTerm n).coeff N) = 0 := by
      funext n
      cases n with
      | ofNat k => rw [Int.ofNat_eq_natCast, gfTerm_nat, PowerSeries.coeff_coe, if_pos hN]; rfl
      | negSucc d => rw [gfTerm_neg, PowerSeries.coeff_coe, if_pos hN]; rfl
    rw [h0, if_pos hN]
    exact ⟨by simp, hasSum_zero⟩
  · obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hN
    rw [if_neg (by omega), Int.toNat_natCast]
    exact gf_nat M

lemma choose_sum (p : ℕ) (hp : 2 ≤ p) : p.choose (p - 2) + (p + 1).choose (p - 1) = p ^ 2 := by
  rw [Nat.choose_symm (by omega), show p - 1 = (p + 1) - 2 by omega, Nat.choose_symm (by omega),
    Nat.choose_succ_succ', Nat.choose_one_right]
  have h2 : 2 * p.choose 2 = p * (p - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2
  nlinarith

lemma a_sq (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : a (p ^ 2 + 1) = (p ^ 2 + 1 : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hodd : Even (p - 1) := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · exact Nat.Odd.sub_odd h odd_one
  have hpos : 0 < p := hp.pos
  have hsq : 9 ≤ p ^ 2 := by nlinarith
  rw [a, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, Nat.divisors_prime_pow hp 2,
    Finset.sum_map]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.Embedding.coeFn_mk,
    pow_zero, pow_one]
  have t1 : term (p ^ 2 + 1) 1 = 1 := by
    simp [term, firstChoose]
  have t2 : term (p ^ 2 + 1) p = p ^ 2 := by
    rw [term, firstChoose, if_pos (by omega), hodd.neg_one_pow, one_mul,
      show p ^ 2 + 1 - 1 = p * p by ring_nf; omega, Nat.mul_div_cancel _ hpos,
      show p ^ 2 + 1 + p - 1 = (p + 1) * p by ring_nf; omega, Nat.mul_div_cancel _ hpos,
      choose_sum p (by omega)]
    push_cast; ring
  have t3 : term (p ^ 2 + 1) (p ^ 2) = 0 := by
    rw [term, firstChoose, if_pos (by omega), show p ^ 2 + 1 - 1 = p ^ 2 by omega,
      Nat.div_self (by omega), show p ^ 2 + 1 + p ^ 2 - 1 = 2 * p ^ 2 by omega,
      Nat.mul_div_cancel _ (by omega), Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [t1, t2, t3]
  ring


end A290003c2Proof

open A290003c2Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a290003_c2.main :=
  ⟨parent_main, gf_all, a_sq⟩
