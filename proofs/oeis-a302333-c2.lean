import OMAStatements.S_oeis_a302333_c2
import Mathlib

/-
The lemmas `sigma_two_pow_eq_mersenne_succ`, `perfect_two_pow_mul_mersenne_of_prime`,
`eq_two_pow_mul_odd` and `eq_two_pow_mul_prime_mersenne_of_even_perfect` below are adapted from
Mathlib's Archive/Wiedijk100Theorems/PerfectNumbers.lean:
Copyright (c) 2020 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson
-/

namespace F2A302333

open ArithmeticFunction Finset

open scoped sigma

theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

theorem perfect_two_pow_mul_mersenne_of_prime (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ', ← sigma_one_apply,
    mul_comm,
    isMultiplicative_sigma.map_mul_of_coprime ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_two_pow_eq_mersenne_succ]
  · simp [pr, sigma_one_apply]
  · positivity

theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n)
    (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

/-! New part: centered 9-gonal numbers. -/

open OMA.S_oeis_a302333_c2

lemma c9_eq (n : ℕ) (h : 1 ≤ n) : c9 n = (3 * n - 2) * (3 * n - 2 + 1) / 2 := by
  unfold c9
  have : 3 * n - 1 = 3 * n - 2 + 1 := by omega
  rw [this, mul_comm]

lemma tri_inj {a b : ℕ} (h : a * (a + 1) = b * (b + 1)) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    have : a * (a + 1) < b * (b + 1) := Nat.mul_lt_mul'' hab (by omega)
    omega
  · exact hab
  · exfalso
    have : b * (b + 1) < a * (a + 1) := Nat.mul_lt_mul'' hab (by omega)
    omega

lemma half_tri_inj {a b : ℕ} (h : a * (a + 1) / 2 = b * (b + 1) / 2) : a = b := by
  have ha : 2 ∣ a * (a + 1) := (Nat.even_mul_succ_self a).two_dvd
  have hb : 2 ∣ b * (b + 1) := (Nat.even_mul_succ_self b).two_dvd
  apply tri_inj
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  rw [hx, hy] at h ⊢
  omega

lemma mersenne_tri (k : ℕ) :
    2 ^ k * mersenne (k + 1) = mersenne (k + 1) * (mersenne (k + 1) + 1) / 2 := by
  rw [succ_mersenne, pow_succ, mul_comm (mersenne (k + 1)), mul_assoc, mul_comm 2,
    ← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]

lemma c9_mersenne (n k : ℕ) (hn : 1 ≤ n) (hk : 3 * n = 2 ^ (k + 1) + 1) :
    c9 n = 2 ^ k * mersenne (k + 1) := by
  rw [c9_eq n hn, mersenne_tri]
  have h1 : 3 * n - 2 = mersenne (k + 1) := by
    unfold mersenne
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega
  rw [h1]

lemma c9_inj {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : c9 n = c9 m) : n = m := by
  rw [c9_eq n hn, c9_eq m hm] at h
  have := half_tri_inj h
  omega

lemma three_dvd_iff (q : ℕ) : 3 ∣ 2 ^ q + 1 ↔ Odd q := by
  rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h4 : 2 ^ q % 3 = 1 := by
      rw [hr, ← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    have : ¬ Odd q := by rw [Nat.not_odd_iff_even]; exact ⟨r, hr⟩
    simp only [this, iff_false]
    omega
  · have h4 : 2 ^ q % 3 = 2 := by
      rw [hr, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have : Odd q := ⟨r, hr⟩
    simp only [this, iff_true]
    omega

lemma q_facts (n q : ℕ) (hp : Nat.Prime (2 ^ q - 1)) (h : 3 * n = 2 ^ q + 1) :
    Nat.Prime q ∧ Odd q :=
  ⟨Nat.Prime.of_mersenne hp, (three_dvd_iff q).1 ⟨n, h.symm⟩⟩

lemma q_pos (q : ℕ) (hp : Nat.Prime (2 ^ q - 1)) : 1 ≤ q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; exact absurd hp Nat.not_prime_zero
  · exact h

lemma part_one (n : ℕ) (hn : 1 ≤ n) :
    (Even (c9 n) ∧ Nat.Perfect (c9 n)) ↔ ∃ q : ℕ, Nat.Prime (2 ^ q - 1) ∧ 3 * n = 2 ^ q + 1 := by
  constructor
  · rintro ⟨ev, perf⟩
    obtain ⟨k, hk, hN⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect ev perf
    refine ⟨k + 1, hk, ?_⟩
    rw [c9_eq n hn, mersenne_tri] at hN
    have := half_tri_inj hN
    unfold mersenne at this
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega
  · rintro ⟨q, hp, hq⟩
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by have := q_pos q hp; omega⟩
    have hk : (mersenne (k + 1)).Prime := hp
    rw [c9_mersenne n k hn hq]
    refine ⟨?_, perfect_two_pow_mul_mersenne_of_prime k hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_one hk
    exact (Nat.even_pow.2 ⟨even_two, hk0⟩).mul_right _

lemma part_two (N : ℕ) (ev : Even N) (perf : Nat.Perfect N) :
    (∃ n : ℕ, 1 ≤ n ∧ c9 n = N) ↔ N ≠ 6 := by
  constructor
  · rintro ⟨n, hn, rfl⟩ h6
    obtain ⟨q, hp, hq⟩ := (part_one n hn).1 ⟨ev, perf⟩
    rw [c9_eq n hn] at h6
    have hq1 := q_pos q hp
    have h3 : 3 * n - 2 = 2 ^ q - 1 := by omega
    rw [h3] at h6
    have : 2 ^ q - 1 = 3 := by
      have h := half_tri_inj (a := 2 ^ q - 1) (b := 3) (by rw [h6])
      exact h
    have hodd := (q_facts n q hp hq).2
    have : 2 ^ q = 4 := by omega
    have : q = 2 := by
      have := Nat.pow_right_injective (le_refl 2) (show 2 ^ q = 2 ^ 2 by omega)
      exact this
    subst this
    exact (by decide : ¬ Odd 2) hodd
  · intro h6
    obtain ⟨k, hk, hN⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect ev perf
    have hq := Nat.Prime.of_mersenne hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_one hk
    have hk1 : k ≠ 1 := by
      rintro rfl
      apply h6
      rw [hN]
      decide
    have hodd : Odd (k + 1) := by
      rcases hq.eq_two_or_odd' with h | h
      · omega
      · exact h
    obtain ⟨n, hn⟩ := (three_dvd_iff (k + 1)).2 hodd
    have hn1 : 1 ≤ n := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      omega
    exact ⟨n, hn1, by rw [c9_mersenne n k hn1 hn.symm, hN]⟩

end F2A302333

theorem OMA.solution : type_of% @OMA.S_oeis_a302333_c2.main := by
  refine ⟨fun n hn => ⟨F2A302333.part_one n hn, fun q hp hq => F2A302333.q_facts n q hp hq⟩,
    fun N ev perf => ⟨F2A302333.part_two N ev perf, fun n m hn hm h1 h2 => ?_⟩⟩
  exact F2A302333.c9_inj hn hm (h1.trans h2.symm)
