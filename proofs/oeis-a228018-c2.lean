import OMAStatements.S_oeis_a228018_c2
import Mathlib

namespace L6A228018

open Finset OMA.S_oeis_a228018_c2

private lemma propsum {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ d ∈ (p ^ m).properDivisors, d = ∑ i ∈ range m, p ^ i := by
  have h1 : ∑ d ∈ (p ^ m).divisors, d = ∑ i ∈ range (m + 1), p ^ i :=
    Nat.sum_divisors_prime_pow hp
  have h2 : ∑ d ∈ (p ^ m).divisors, d = (∑ d ∈ (p ^ m).properDivisors, d) + p ^ m :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  rw [Finset.sum_range_succ] at h1
  omega

private lemma mers {p : ℕ} (hp : p.Prime) (h : a025475 (1 + p)) : ∃ t : ℕ, p = 2 ^ t - 1 := by
  have hp2 := hp.two_le
  rcases h with h | ⟨hpp, hnp⟩
  · omega
  · obtain ⟨q, k, hq, hk, hqk⟩ := hpp
    have hq2 : q.Prime := Nat.prime_iff.mpr hq
    have hkk : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h2 | h2
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one] at hqk
        exact absurd (hqk ▸ hq2) hnp
      · exact h2
    have hdvd : (q - 1) ∣ p := by
      have h1 : (q - 1) ∣ q ^ k - 1 := Nat.sub_one_dvd_pow_sub_one q k
      have h2 : q ^ k - 1 = p := by omega
      rwa [h2] at h1
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · have hq22 : q = 2 := by have := hq2.two_le; omega
      subst hq22
      exact ⟨k, by omega⟩
    · exfalso
      have hlt : q < q ^ k := by
        calc q = q ^ 1 := (pow_one q).symm
          _ < q ^ k := Nat.pow_lt_pow_right hq2.one_lt hkk
      omega

/-- The geometric sum over a block divides the geometric sum over a multiple of the block. -/
private lemma gsdvd (q a k : ℕ) : (∑ i ∈ range a, q ^ i) ∣ ∑ i ∈ range (a * k), q ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsplit : a * (k + 1) = a * k + a := by ring
      rw [hsplit, Finset.sum_range_add]
      refine Nat.dvd_add ih ?_
      have : ∀ i, q ^ (a * k + i) = q ^ (a * k) * q ^ i := fun i => pow_add q (a * k) i
      simp only [this, ← Finset.mul_sum]
      exact Dvd.intro_left _ rfl

/-- Splitting an even geometric sum. -/
private lemma split2 (p n : ℕ) : ∑ i ∈ range (2 * n), p ^ i = (1 + p) * ∑ i ∈ range n, (p ^ 2) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- A sum of n odd powers has the parity of n. -/
private lemma parsum {p : ℕ} (hp : Odd p) (n : ℕ) : (∑ i ∈ range n, (p ^ 2) ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hodd : ((p ^ 2) ^ n) % 2 = 1 := Nat.odd_iff.mp (((hp.pow).pow))
      rw [Finset.sum_range_succ]
      omega


private lemma partA {p : ℕ} (hp : p.Prime) : a228018 (p ^ 2) ↔ ∃ t : ℕ, p = 2 ^ t - 1 := by
  have hp2 := hp.two_le
  constructor
  · rintro ⟨-, h2⟩
    rw [propsum hp 2] at h2
    have he : ∑ i ∈ range 2, p ^ i = 1 + p := by
      simp [Finset.sum_range_succ]
    rw [he] at h2
    exact mers hp h2
  · rintro ⟨t, ht⟩
    have htt : 2 ≤ t := by
      by_contra hc
      have : (2 : ℕ) ^ t ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp at this; omega
    have h2t : (1 : ℕ) + p = 2 ^ t := by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) htt
      norm_num at this; omega
    refine ⟨Or.inr ⟨⟨p, 2, Nat.prime_iff.mp hp, by norm_num, rfl⟩, ?_⟩, ?_⟩
    · rw [pow_two]
      exact Nat.not_prime_mul (by omega) (by omega)
    · rw [propsum hp 2]
      have he : ∑ i ∈ range 2, p ^ i = 1 + p := by simp [Finset.sum_range_succ]
      rw [he, h2t]
      refine Or.inr ⟨⟨2, t, Nat.prime_iff.mp Nat.prime_two, by omega, rfl⟩, ?_⟩
      have hsplit : (2 : ℕ) ^ t = 2 * 2 ^ (t - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hge : (2 : ℕ) ^ 1 ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hsplit]
      exact Nat.not_prime_mul (by omega) (by simp at hge; omega)

private lemma partB {p m : ℕ} (hp : p.Prime) (hodd : Odd p) (hme : Even m) (h : a228018 (p ^ m)) :
    m = 2 := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨t, ht⟩
    omega
  obtain ⟨n, hn⟩ := hme
  have hm2 : m = 2 * n := by omega
  obtain ⟨-, h2⟩ := h
  rw [propsum hp m, hm2, split2 p n] at h2
  set T : ℕ := ∑ i ∈ range n, (p ^ 2) ^ i with hT
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      rw [h0] at hT
      simp at hT
      rw [hT] at h2
      simp at h2
      rcases h2 with h2 | ⟨hpp, -⟩
      · omega
      · obtain ⟨q, k, hq, hk, hqk⟩ := hpp
        have hq0 : q ≠ 0 := hq.ne_zero
        have : q ^ k = 0 := hqk
        have hk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
        exact hk0 this
    · exact h0
  have hT1 : 1 ≤ T := by
    obtain ⟨r, hr⟩ : ∃ r, n = 1 + r := ⟨n - 1, by omega⟩
    rw [hT, hr, Finset.sum_range_add]
    have hone : ∑ i ∈ range 1, (p ^ 2) ^ i = 1 := by simp
    omega
  have hbig : 4 ≤ (1 + p) * T := by nlinarith
  have hpp : IsPrimePow ((1 + p) * T) ∧ ¬ ((1 + p) * T).Prime := by
    rcases h2 with h2 | h2
    · omega
    · exact h2
  obtain ⟨q, k, hq, hk, hqk⟩ := hpp.1
  have hq2 : q.Prime := Nat.prime_iff.mpr hq
  have heven : 2 ∣ (1 + p) * T := by
    rcases hodd with ⟨t, ht⟩
    exact Dvd.dvd.mul_right ⟨t + 1, by omega⟩ T
  have hqe : q = 2 := by
    have h2d : (2 : ℕ) ∣ q ^ k := by rw [hqk]; exact heven
    have hd := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2d
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq2).mp hd).symm
  subst hqe
  rcases Nat.even_or_odd n with hne | hno
  · exfalso
    obtain ⟨n2, hn2⟩ := hne
    have hm4 : m = 4 * n2 := by omega
    have hdvd4 : (∑ i ∈ range 4, p ^ i) ∣ (1 + p) * T := by
      have h1 := gsdvd p 4 n2
      rw [← hm4, hm2, split2 p n] at h1
      exact h1
    have hfac : ∑ i ∈ range 4, p ^ i = (1 + p) * (1 + p ^ 2) := by
      simp [Finset.sum_range_succ]
      ring
    have step : (1 + p ^ 2) ∣ ∑ i ∈ range 4, p ^ i := by
      rw [hfac]; exact dvd_mul_left _ _
    have hdvd2 : (1 + p ^ 2) ∣ 2 ^ k := by rw [hqk]; exact step.trans hdvd4
    obtain ⟨c, hc, hcc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
    obtain ⟨t, ht⟩ := hodd
    obtain ⟨u, hu⟩ := Nat.even_mul_succ_self t
    have hsq : p ^ 2 = 8 * u + 1 := by
      have h1 : p ^ 2 = 4 * (t * (t + 1)) + 1 := by rw [ht]; ring
      omega
    have hsq9 : 9 ≤ p ^ 2 := by nlinarith
    have hge : (10 : ℕ) ≤ 2 ^ c := by rw [← hcc]; omega
    have hc4 : 4 ≤ c := by
      by_contra hcn
      have hle : (2 : ℕ) ^ c ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hle
      omega
    have h8 : (8 : ℕ) ∣ 2 ^ c := by
      have hd : (2 : ℕ) ^ 3 ∣ 2 ^ c := pow_dvd_pow 2 (by omega)
      norm_num at hd
      exact hd
    rw [← hcc] at h8
    omega
  · have hTd : T ∣ 2 ^ k := by rw [hqk]; exact dvd_mul_left T (1 + p)
    obtain ⟨c, hc, hcc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hTd
    have hTodd : T % 2 = 1 := by
      have hn2 := Nat.odd_iff.mp hno
      rw [hT, parsum hodd n]
      omega
    have hc0 : c = 0 := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · exact h0
      · exfalso
        have hd : (2 : ℕ) ∣ 2 ^ c := dvd_pow_self 2 (by omega)
        rw [← hcc] at hd
        omega
    rw [hc0] at hcc
    norm_num at hcc
    have hn' : n = 1 := by
      by_contra hne2
      have hn2 : 2 ≤ n := by omega
      obtain ⟨r, hr⟩ : ∃ r, n = 2 + r := ⟨n - 2, by omega⟩
      have hge : (1 : ℕ) + p ^ 2 ≤ T := by
        rw [hT, hr, Finset.sum_range_add]
        have htwo : ∑ i ∈ range 2, (p ^ 2) ^ i = 1 + p ^ 2 := by
          simp [Finset.sum_range_succ]
        omega
      nlinarith
    omega

end L6A228018

theorem OMA.solution : type_of% @OMA.S_oeis_a228018_c2.main :=
  ⟨fun p hp => L6A228018.partA hp, fun p m hp ho he h => L6A228018.partB hp ho he h⟩
