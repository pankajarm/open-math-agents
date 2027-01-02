import OMAStatements.S_oeis_a307740_c2
import Mathlib

namespace A307740Pf
open OMA.S_oeis_a307740_c2

theorem dvd_of_coprime_sigma {k : ℕ} (h : k ∣ Nat.lcm (tau k) (sigma k)) (hc : Nat.Coprime k (sigma k)) :
    k ∣ tau k := by
  have h2 : k ∣ tau k * sigma k := h.trans (Nat.lcm_dvd_mul _ _)
  exact hc.dvd_of_dvd_mul_right h2

theorem tau_pp {p : ℕ} (hp : p.Prime) (e : ℕ) : tau (p ^ e) = e + 1 := by
  unfold tau
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem sigma_pp {p : ℕ} (hp : p.Prime) (e : ℕ) : sigma (p ^ e) = 1 + p * ∑ i ∈ Finset.range e, p ^ i := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

theorem coprime_sigma_pp {p : ℕ} (hp : p.Prime) (e : ℕ) : Nat.Coprime (p ^ e) (sigma (p ^ e)) := by
  apply Nat.Coprime.pow_left
  rw [Nat.Prime.coprime_iff_not_dvd hp, sigma_pp hp]
  intro hd
  have h1 : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p _)).mp hd
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

theorem two_pow_gt (e : ℕ) (he : 2 ≤ e) : e + 1 < 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem pp_part {p e : ℕ} (hp : p.Prime) : IsTerm (p ^ e) ↔ p ^ e = 1 ∨ p ^ e = 2 := by
  constructor
  · rintro ⟨_, h⟩
    have hd := dvd_of_coprime_sigma h (coprime_sigma_pp hp e)
    rw [tau_pp hp] at hd
    have hle : p ^ e ≤ e + 1 := Nat.le_of_dvd (by omega) hd
    have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
    rcases Nat.lt_or_ge e 2 with he | he
    · interval_cases e
      · left; simp
      · right
        have : p ≤ 2 := by simpa using hle
        have := hp.two_le
        simp; omega
    · exfalso
      have h3 : e + 1 < 2 ^ e := two_pow_gt e he
      omega
  · rintro (h | h)
    · rw [h]; refine ⟨le_refl 1, ?_⟩; simp [tau, sigma]
    · rw [h]; refine ⟨by norm_num, ?_⟩
      have ht : tau 2 = 2 := by decide
      rw [ht]; exact Nat.dvd_lcm_left 2 _

theorem prime_dvd_lcm {p a b : ℕ} (hp : p.Prime) (h : p ∣ Nat.lcm a b) : p ∣ a ∨ p ∣ b :=
  (Nat.Prime.dvd_mul hp).1 (h.trans (Nat.lcm_dvd_mul a b))

theorem pq_part {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    IsTerm (p * q) ↔ p * q = 6 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq.ne
  have ht : tau (p * q) = 4 := by
    unfold tau
    rw [Nat.Coprime.card_divisors_mul hcop, Nat.Prime.divisors hp, Nat.Prime.divisors hq]
    rw [Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]
  have hs : sigma (p * q) = (p + 1) * (q + 1) := by
    unfold sigma
    rw [Nat.Coprime.sum_divisors_mul hcop, Nat.Prime.sum_divisors hp, Nat.Prime.sum_divisors hq]
  constructor
  · rintro ⟨_, h⟩
    rw [ht, hs] at h
    have hpd : p ∣ Nat.lcm 4 ((p + 1) * (q + 1)) := (dvd_mul_right p q).trans h
    have hqd : q ∣ Nat.lcm 4 ((p + 1) * (q + 1)) := (dvd_mul_left q p).trans h
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    -- q divides p + 1
    have hq1 : q ∣ p + 1 := by
      rcases prime_dvd_lcm hq hqd with h4 | h4
      · exfalso
        have h4' : q ∣ 2 ^ 2 := by simpa using h4
        have := Nat.Prime.dvd_of_dvd_pow hq h4'
        have := Nat.le_of_dvd (by norm_num) this
        omega
      · rcases (Nat.Prime.dvd_mul hq).1 h4 with h5 | h5
        · exact h5
        · exfalso
          have h6 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).mp h5
          exact hq.one_lt.ne' (Nat.dvd_one.1 h6)
    have hqe : q = p + 1 := le_antisymm (Nat.le_of_dvd (by omega) hq1) hpq
    have hpe : p = 2 := by
      rcases Nat.even_or_odd p with he | ho
      · exact (Nat.Prime.even_iff hp).1 he
      · exfalso
        have hqe' : Even q := by rw [hqe]; exact ho.add_one
        have := (Nat.Prime.even_iff hq).1 hqe'
        omega
    subst hpe; subst hqe; rfl
  · intro h6
    have hp2 := hp.two_le
    have hpq' : p = 2 ∧ q = 3 := by
      have hdp : p ∣ 6 := ⟨q, h6.symm⟩
      have hp6 : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdp
      have hq3 : q ≤ 3 := by nlinarith
      interval_cases q <;> interval_cases p <;> simp_all
    obtain ⟨rfl, rfl⟩ := hpq'
    refine ⟨by norm_num, ?_⟩
    rw [ht, hs]; decide

end A307740Pf

open OMA.S_oeis_a307740_c2 A307740Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a307740_c2.main := by
  refine ⟨fun k hk hd => ⟨hk, hd.trans (Nat.dvd_lcm_right _ _)⟩, fun p e hp => pp_part hp,
    fun p q hp hq hpq => pq_part hp hq hpq⟩
