import OMAStatements.S_mo_451789
import Mathlib

namespace OMA.S_mo_451789

private lemma ad_iterate {R : Type} [Ring R] (x y : R) (m : ℕ) :
    (ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
      (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ad, Finset.mul_sum, Finset.sum_mul]
    have hL : ∑ i ∈ Finset.range (m + 1),
        x * ((-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i) =
      ∑ i ∈ Finset.range (m + 1),
        (-1) ^ i * (m.choose i : R) * x ^ (m + 1 - i) * y * x ^ i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : x * x ^ (m - i) = x ^ (m + 1 - i) := by
        rw [← pow_succ', Nat.succ_sub him]
      have hcomm1 : x * (-1 : R) ^ i = (-1 : R) ^ i * x :=
        (Commute.neg_one_right x).pow_right i
      have hcomm2 : x * (m.choose i : R) = (m.choose i : R) * x :=
        (Nat.cast_commute (m.choose i) x).symm
      calc x * ((-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i)
          = (x * (-1) ^ i) * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by simp only [mul_assoc]
        _ = (-1) ^ i * (x * (m.choose i : R)) * x ^ (m - i) * y * x ^ i := by
            rw [hcomm1]; simp only [mul_assoc]
        _ = (-1) ^ i * (m.choose i : R) * (x * x ^ (m - i)) * y * x ^ i := by
            rw [hcomm2]; simp only [mul_assoc]
        _ = (-1) ^ i * (m.choose i : R) * x ^ (m + 1 - i) * y * x ^ i := by rw [hpow]
    have hR : -(∑ i ∈ Finset.range (m + 1),
        (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i * x) =
      ∑ i ∈ Finset.range (m + 1),
        (-1) ^ (i + 1) * (m.choose i : R) * x ^ (m - i) * y * x ^ (i + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ (-1 : R) i, pow_succ x i]
      simp only [mul_neg, mul_one, neg_mul, mul_assoc]
    rw [hL, sub_eq_add_neg, hR]
    rw [Finset.sum_range_succ' (fun i => (-1) ^ i * (m.choose i : R) * x ^ (m + 1 - i) * y * x ^ i),
      Finset.sum_range_succ (fun i => (-1) ^ (i + 1) * (m.choose i : R) * x ^ (m - i) * y * x ^ (i + 1))]
    rw [Finset.sum_range_succ' (fun i => (-1) ^ i * ((m + 1).choose i : R) * x ^ (m + 1 - i) * y * x ^ i)]
    rw [Finset.sum_range_succ (fun k => (-1) ^ (k + 1) * ((m + 1).choose (k + 1) : R) * x ^ (m + 1 - (k + 1)) * y * x ^ (k + 1))]
    have hmid :
        (∑ k ∈ Finset.range m,
          (-1) ^ (k + 1) * (m.choose (k + 1) : R) * x ^ (m + 1 - (k + 1)) * y * x ^ (k + 1)) +
        (∑ k ∈ Finset.range m,
          (-1) ^ (k + 1) * (m.choose k : R) * x ^ (m - k) * y * x ^ (k + 1)) =
        ∑ k ∈ Finset.range m,
          (-1) ^ (k + 1) * ((m + 1).choose (k + 1) : R) * x ^ (m + 1 - (k + 1)) * y * x ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
      simp only [mul_add, add_mul, add_comm]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
      pow_zero, mul_one, one_mul]
    rw [← hmid]
    abel

private lemma ad_prime {R : Type} [Ring R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] (x y : R) :
    (ad x)^[p] y = ad (x ^ p) y := by
  rw [ad_iterate]
  have hp_pos : 0 < p := hp.out.pos
  have hsum : ∑ i ∈ Finset.range (p + 1),
      (-1) ^ i * (p.choose i : R) * x ^ (p - i) * y * x ^ i =
      x ^ p * y + (-1) ^ p * y * x ^ p := by
    have hrange : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    have hzero : ∑ k ∈ Finset.range (p - 1),
        (-1) ^ (k + 1) * (p.choose (k + 1) : R) * x ^ (p - (k + 1)) * y * x ^ (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k + 1 < p := by
        have := Finset.mem_range.mp hk
        omega
      have hdvd : p ∣ p.choose (k + 1) := hp.out.dvd_choose_self (by omega) hklt
      have hcast : (p.choose (k + 1) : R) = 0 := (CharP.cast_eq_zero_iff R p _).mpr hdvd
      simp [hcast]
    rw [Finset.sum_range_succ, ← hrange, Finset.sum_range_succ']
    simp only [hrange, hzero, zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
      Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, one_mul]
  rw [hsum, ad]
  rcases hp.out.eq_two_or_odd with rfl | hodd
  · have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hneg : (-1 : R) = 1 := by
      have h11 : (1 : R) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
      exact neg_eq_iff_add_eq_zero.mpr h11
    simp only [hneg, one_pow, one_mul, sub_eq_add_neg]
    have hneg_yx : -(y * x ^ 2) = y * x ^ 2 := by
      have h1 : (-1 : R) * (y * x ^ 2) = 1 * (y * x ^ 2) := congrArg (· * (y * x ^ 2)) hneg
      simpa using h1
    rw [hneg_yx]
  · have hneg1 : (-1 : R) ^ p = -1 := by
      obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
      simp [pow_succ, pow_mul]
    rw [hneg1, neg_one_mul, neg_mul, ← sub_eq_add_neg]

private lemma ad_prime_pow {R : Type} [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (x y : R) (k : ℕ) :
    (ad x)^[p ^ k] y = ad (x ^ (p ^ k)) y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    have hfn : (ad x)^[p ^ k] = ad (x ^ (p ^ k)) := funext ih
    rw [pow_succ, Function.iterate_mul, hfn, ad_prime p (x ^ (p ^ k)) y, ← pow_mul]

private theorem w_main :
    (∀ (R : Type) [Ring R] (x y : R) (m : ℕ),
      (ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
        (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i) ∧
    (∀ (R : Type) [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R),
      (ad x)^[p] y = ad (x ^ p) y) ∧
    (∀ (R : Type) [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R) (k : ℕ),
      (ad x)^[p ^ k] y = ad (x ^ (p ^ k)) y) :=
  ⟨fun _ _ x y m => ad_iterate x y m,
   fun _ _ p _ _ x y => ad_prime p x y,
   fun _ _ p _ _ x y k => ad_prime_pow p x y k⟩

end OMA.S_mo_451789

theorem OMA.solution : type_of% @OMA.S_mo_451789.main := OMA.S_mo_451789.w_main
