import OMAStatements.S_oeis_a260147_c2
import Mathlib

/-!
Route. The first conjunct is the parent proof, copied with credit (lemma parent below).
Second conjunct: write the divisor sums over pairs (e, f) with e * f = j. For odd j every divisor
is odd and the
terms C(e, f - 1) - C(f, e - 1) cancel under the swap e <-> f (oddpart). For j = 2m, the odd
divisors of 2m are those of m; in a(m), after the substitution k -> m / k, the terms with m / k odd are
exactly the terms of B(2m), and the terms with m / k even cancel in pairs under the involution
j -> 2 (m / j) of the even divisors of m (evenswap).
-/

namespace P260147
open OMA.S_oeis_a260147_c2 Finset

lemma dd {n e : ℕ} (h : e ∈ n.divisors) : n / (n / e) = e :=
  Nat.div_div_self (Nat.mem_divisors.1 h).1 (Nat.mem_divisors.1 h).2

lemma oddpart (m : ℕ) : B (2 * m + 1) = 0 := by
  rw [B, if_neg (by omega)]
  set n := 2 * m + 1 with hn
  have hf : n.divisors.filter Odd = n.divisors := by
    apply filter_true_of_mem
    intro e he
    have := Nat.dvd_of_mem_divisors he
    exact Odd.of_dvd_nat (by rw [hn]; exact odd_two_mul_add_one m) this
  rw [hf]
  have hs : ∀ e ∈ n.divisors, ((Nat.choose e (n / e - 1) : ℤ) + (-1) ^ (n / e) * (Nat.choose (n / e) (e - 1) : ℤ))
      = (Nat.choose e (n / e - 1) : ℤ) - (Nat.choose (n / e) (n / (n / e) - 1) : ℤ) := by
    intro e he
    have ho : Odd (n / e) := Odd.of_dvd_nat (by rw [hn]; exact odd_two_mul_add_one m)
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he))
    rw [ho.neg_one_pow, dd he]; ring
  rw [sum_congr rfl hs, sum_sub_distrib,
    Nat.sum_div_divisors n (fun d => (Nat.choose d (n / d - 1) : ℤ)), sub_self]


lemma inv {m j : ℕ} (hj : j ∈ m.divisors) (he : ¬Odd j) :
    2 * (m / j) ∈ m.divisors ∧ ¬Odd (2 * (m / j)) ∧ 2 * (m / (2 * (m / j))) = j := by
  have hm : m ≠ 0 := (Nat.mem_divisors.1 hj).2
  obtain ⟨t, ht⟩ := Nat.dvd_of_mem_divisors hj
  obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.1 he
  have hj0 : 0 < j := Nat.pos_of_mem_divisors hj
  have h1 : m / j = t := Nat.div_eq_of_eq_mul_left hj0 (by rw [ht]; ring)
  have ht0 : 0 < t := by rcases Nat.eq_zero_or_pos t with h | h; · simp [h] at ht; omega
                         · exact h
  have h2 : m / (2 * t) = s := Nat.div_eq_of_eq_mul_left (by omega) (by rw [ht, hs]; ring)
  rw [h1, h2]
  refine ⟨Nat.mem_divisors.2 ⟨⟨s, by rw [ht, hs]; ring⟩, hm⟩, by simp, by omega⟩

lemma evenswap (m : ℕ) :
    ∑ j ∈ m.divisors.filter (fun j => ¬Odd j), (Nat.choose (2 * (m / j)) (j - 1) : ℤ) =
      ∑ j ∈ m.divisors.filter (fun j => ¬Odd j), (Nat.choose j (2 * (m / j) - 1) : ℤ) := by
  apply Finset.sum_nbij' (fun j => 2 * (m / j)) (fun j => 2 * (m / j))
  · intro j hj
    simp only [mem_coe, mem_filter] at hj ⊢
    exact ⟨(inv hj.1 hj.2).1, (inv hj.1 hj.2).2.1⟩
  · intro j hj
    simp only [mem_coe, mem_filter] at hj ⊢
    exact ⟨(inv hj.1 hj.2).1, (inv hj.1 hj.2).2.1⟩
  · intro j hj
    simp only [mem_coe, mem_filter] at hj
    exact (inv hj.1 hj.2).2.2
  · intro j hj
    simp only [mem_coe, mem_filter] at hj
    exact (inv hj.1 hj.2).2.2
  · intro j hj
    simp only [mem_filter] at hj
    rw [(inv hj.1 hj.2).2.2]

lemma oddfilter (m : ℕ) (hm : m ≠ 0) : (2 * m).divisors.filter Odd = m.divisors.filter Odd := by
  ext e
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h, _⟩, ho⟩
    refine ⟨⟨?_, hm⟩, ho⟩
    have hc : Nat.Coprime e 2 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (by rintro ⟨r, hr⟩; obtain ⟨q, hq⟩ := ho; omega))
    exact hc.dvd_of_dvd_mul_left h
  · rintro ⟨⟨h, _⟩, ho⟩
    exact ⟨⟨h.mul_left 2, by omega⟩, ho⟩

lemma evenpart (m : ℕ) (hm : m ≠ 0) : B (2 * m) = a m := by
  rw [B, if_neg (by omega), a, if_neg hm, oddfilter m hm]
  have hB : ∀ e ∈ m.divisors.filter Odd,
      ((Nat.choose e (2 * m / e - 1) : ℤ) + (-1) ^ (2 * m / e) * (Nat.choose (2 * m / e) (e - 1) : ℤ))
      = (Nat.choose e (2 * (m / e) - 1) : ℤ) + (Nat.choose (2 * (m / e)) (e - 1) : ℤ) := by
    intro e he
    have hd := Nat.dvd_of_mem_divisors (mem_filter.1 he).1
    rw [Nat.mul_div_assoc 2 hd, pow_mul]; simp
  rw [sum_congr rfl hB, sum_add_distrib]
  have h1 := Nat.sum_div_divisors m (fun j => (Nat.choose (2 * (m / j)) (j - 1) : ℤ))
  have h2 := Nat.sum_div_divisors m (fun j => (-1) ^ (j + 1) * (Nat.choose j (2 * (m / j) - 1) : ℤ))
  have hA : ∀ k ∈ m.divisors, ((Nat.choose (2 * k) (m / k - 1) : ℤ)
      + (-1) ^ (m / k + 1) * (Nat.choose (m / k) (2 * k - 1) : ℤ)) =
      (Nat.choose (2 * (m / (m / k))) (m / k - 1) : ℤ) +
        (-1) ^ (m / k + 1) * (Nat.choose (m / k) (2 * (m / (m / k)) - 1) : ℤ) := by
    intro k hk; rw [dd hk]
  rw [sum_congr rfl hA, sum_add_distrib]
  rw [h1, h2, ← sum_filter_add_sum_filter_not m.divisors Odd (fun j => (Nat.choose (2 * (m / j)) (j - 1) : ℤ)),
    ← sum_filter_add_sum_filter_not m.divisors Odd
      (fun j => (-1) ^ (j + 1) * (Nat.choose j (2 * (m / j) - 1) : ℤ)), evenswap]
  have ho : ∀ j ∈ m.divisors.filter Odd, (-1 : ℤ) ^ (j + 1) * (Nat.choose j (2 * (m / j) - 1) : ℤ) =
      (Nat.choose j (2 * (m / j) - 1) : ℤ) := by
    intro j hj; rw [(mem_filter.1 hj).2.add_one.neg_one_pow]; ring
  have hev : ∀ j ∈ m.divisors.filter (fun j => ¬Odd j),
      (-1 : ℤ) ^ (j + 1) * (Nat.choose j (2 * (m / j) - 1) : ℤ) = -(Nat.choose j (2 * (m / j) - 1) : ℤ) := by
    intro j hj
    have : Odd (j + 1) := (Nat.not_odd_iff_even.1 (mem_filter.1 hj).2).add_one
    rw [this.neg_one_pow]; ring
  rw [sum_congr rfl ho, sum_congr rfl hev, sum_neg_distrib]
  ring

end P260147

namespace P260147

/-! The parent statement and its proof, copied from the upstream proofs/oeis-a260147.lean (proof by
zarnab222-dev, pull request 46381, shortened by Air-crypto, pull request 51169, with a later small
edit upstream). Only the namespace of `a` is changed. -/

-- For m = 2^n the j-th first binomial cancels the (n-1-j)-th second one, leaving the term j = n, which is 1.
-- For a prime p > 3 only the divisors 1 and p contribute, giving p and 1.

open Finset in
theorem parent : (∀ n : ℕ, 0 < n → OMA.S_oeis_a260147_c2.a (2 ^ n) = 1) ∧
    (∀ p : ℕ, p.Prime → 3 < p → OMA.S_oeis_a260147_c2.a p = (p : ℤ) + 1) := by
  constructor
  · intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    unfold OMA.S_oeis_a260147_c2.a
    rw [if_neg (by positivity), Nat.sum_divisors_prime_pow Nat.prime_two, sum_range_succ]
    have hdiv : ∀ j ≤ n + 1, 2 ^ (n + 1) / 2 ^ j = 2 ^ (n + 1 - j) := fun j hj =>
      Nat.pow_div hj (by norm_num)
    have hlast : 1 < 2 * 2 ^ (n + 1) - 1 := by
      have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hcancel : ∑ j ∈ range (n + 1), ((Nat.choose (2 * 2 ^ j) (2 ^ (n + 1) / 2 ^ j - 1) : ℤ) +
        (-1) ^ (2 ^ (n + 1) / 2 ^ j + 1) * (Nat.choose (2 ^ (n + 1) / 2 ^ j) (2 * 2 ^ j - 1) : ℤ)) = 0 := by
      rw [sum_add_distrib, ← sum_range_reflect
        (fun j => (Nat.choose (2 * 2 ^ j) (2 ^ (n + 1) / 2 ^ j - 1) : ℤ)) (n + 1),
        ← sum_add_distrib]
      refine sum_eq_zero fun j hj => ?_
      have hj' : j ≤ n := by have := mem_range.1 hj; omega
      rw [hdiv _ (by omega), hdiv j (by omega), ← pow_succ', ← pow_succ',
        show n + 1 - 1 - j + 1 = n + 1 - j by omega,
        show n + 1 - (n + 1 - 1 - j) = j + 1 by omega,
        show n + 1 - j = (n - j) + 1 by omega]
      have : Odd (2 ^ (n - j + 1) + 1) := by
        rw [pow_succ']; exact odd_two_mul_add_one _
      rw [this.neg_one_pow]
      ring
    rw [hcancel, Nat.div_self (by positivity), Nat.choose_eq_zero_of_lt hlast]
    simp
  · intro p hp h3
    unfold OMA.S_oeis_a260147_c2.a
    rw [if_neg hp.ne_zero, hp.sum_divisors, Nat.div_self hp.pos, Nat.div_one,
      Nat.choose_eq_zero_of_lt (show 2 * 1 < p - 1 by
        have : p ≠ 4 := by rintro rfl; revert hp; decide
        omega),
      Nat.choose_eq_zero_of_lt (show 1 < 2 * p - 1 by omega)]
    have : Even (p + 1) := (hp.odd_of_ne_two (by omega)).add_one
    rw [this.neg_one_pow]
    simp
    try ring

theorem bala (m : ℕ) : OMA.S_oeis_a260147_c2.B (2 * m) = OMA.S_oeis_a260147_c2.a m ∧
    OMA.S_oeis_a260147_c2.B (2 * m + 1) = 0 := by
  refine ⟨?_, oddpart m⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [OMA.S_oeis_a260147_c2.B, OMA.S_oeis_a260147_c2.a]
  · exact evenpart m (by omega)

end P260147

theorem OMA.solution : type_of% @OMA.S_oeis_a260147_c2.main :=
  ⟨P260147.parent, P260147.bala⟩
