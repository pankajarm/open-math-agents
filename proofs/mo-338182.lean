import OMAStatements.S_mo_338182
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_338182.Pf

open OMA.S_mo_338182 ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem sumBelow_le {n b : ℕ} (hn : Nat.Perfect n) (hb : b ∣ n) (hbn : b < n) :
    sumBelow n b ≤ n - b := by
  have hsub : insert b (n.divisors.filter (· < b)) ⊆ n.properDivisors := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | hx
    · exact ⟨hb, hbn⟩
    · rw [Finset.mem_filter, Nat.mem_divisors] at hx
      exact ⟨hx.1.1, by omega⟩
  have hnot : b ∉ n.divisors.filter (· < b) := by simp
  have h1 := Finset.sum_le_sum_of_subset hsub (f := id)
  rw [Finset.sum_insert hnot] at h1
  have h2 : ∑ i ∈ n.properDivisors, i = n := hn.1
  simp only [id] at h1
  unfold sumBelow
  omega

theorem one_lt {n : ℕ} (hn : Nat.Perfect n) : 1 < n := by
  rcases hn with ⟨h1, h2⟩
  rcases Nat.lt_or_ge 1 n with h | h
  · exact h
  · interval_cases n
    · simp at h1

theorem not_prime {n : ℕ} (hn : Nat.Perfect n) : ¬ n.Prime := by
  intro hp
  have := hn.1
  rw [Nat.Prime.sum_properDivisors hp] at this
  exact hp.one_lt.ne this

theorem rad_lt {n : ℕ} (hodd : Odd n) (hn : Nat.Perfect n) :
    squarefreeRadical n < n := by
  have hd : squarefreeRadical n ∣ n := Nat.prod_primeFactors_dvd n
  have hpos : 0 < n := hn.2
  rcases lt_or_eq_of_le (Nat.le_of_dvd hpos hd) with h | h
  · exact h
  exfalso
  have hsig : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).1 hn
  have hprod : σ 1 n = ∏ p ∈ n.primeFactors, (p + 1) := by
    conv_lhs => rw [← h]
    unfold squarefreeRadical
    rw [isMultiplicative_sigma.map_prod_of_prime _ (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    apply Finset.prod_congr rfl
    intro p hp
    have := sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp) (i := 1)
    simp only [pow_one] at this
    rw [this]; simp [Finset.sum_range_succ]; ring
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hsig, hprod, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have : Odd p := Odd.of_dvd_nat hodd hpd
    rcases this with ⟨k, rfl⟩
    exact ⟨k + 1, by ring⟩
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have : 2 ^ 2 ∣ 2 * n := (Nat.pow_dvd_pow 2 (by omega)).trans hdvd
    rcases hodd with ⟨k, rfl⟩
    omega
  have hne : n.primeFactors.Nonempty := by
    rw [Nat.nonempty_primeFactors]; exact one_lt hn
  obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.1 hcard
  have heq : n.primeFactors = {p} := by
    rcases Finset.subset_singleton_iff.1 hp with h0 | h0
    · rw [h0] at hne; simp at hne
    · exact h0
  have : n = p := by
    rw [← h]; unfold squarefreeRadical; rw [heq]; simp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [heq]; simp)
  exact not_prime hn (this ▸ hpp)

theorem main' : ∀ n : ℕ, Odd n → Nat.Perfect n →
      (1 + ∑ p ∈ n.primeFactors.filter (· < greatestPrimeFactor n), p)
          ≤ sumBelow n (greatestPrimeFactor n) ∧
      sumBelow n (greatestPrimeFactor n) ≤ n - greatestPrimeFactor n ∧
      (∑ d ∈ (squarefreeRadical n).properDivisors, d) ≤ sumBelow n (squarefreeRadical n) ∧
      sumBelow n (squarefreeRadical n) ≤ n - squarefreeRadical n := by
  intro n hodd hn
  have hpos : 0 < n := hn.2
  have hne : n.primeFactors.Nonempty := by
    rw [Nat.nonempty_primeFactors]; exact one_lt hn
  obtain ⟨P, hPm, hPeq⟩ := Finset.exists_mem_eq_sup _ hne id
  have hG : greatestPrimeFactor n = P := hPeq
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hPm
  have hPd : P ∣ n := Nat.dvd_of_mem_primeFactors hPm
  have hPlt : P < n := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd hpos hPd) with h | h
    · exact h
    · exact absurd (h ▸ hPp) (not_prime hn)
  have hrd : squarefreeRadical n ∣ n := Nat.prod_primeFactors_dvd n
  refine ⟨?_, ?_, ?_, sumBelow_le hn hrd (rad_lt hodd hn)⟩
  · rw [hG]
    have h1 : (1 : ℕ) ∉ n.primeFactors.filter (· < P) := by
      simp [Nat.mem_primeFactors, Nat.not_prime_one]
    have e : 1 + ∑ p ∈ n.primeFactors.filter (· < P), p = ∑ p ∈ insert 1 (n.primeFactors.filter (· < P)), p := by
      rw [Finset.sum_insert h1]
    rw [e]
    unfold sumBelow
    apply Finset.sum_le_sum_of_subset
    intro x hx
    rw [Finset.mem_insert] at hx
    rw [Finset.mem_filter, Nat.mem_divisors]
    rcases hx with rfl | hx
    · exact ⟨⟨one_dvd _, hpos.ne'⟩, hPp.one_lt⟩
    · rw [Finset.mem_filter] at hx
      exact ⟨⟨Nat.dvd_of_mem_primeFactors hx.1, hpos.ne'⟩, hx.2⟩
  · rw [hG]; exact sumBelow_le hn hPd hPlt
  · unfold sumBelow
    apply Finset.sum_le_sum_of_subset
    intro x hx
    rw [Nat.mem_properDivisors] at hx
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hx.1.trans hrd, hpos.ne'⟩, hx.2⟩

end OMA.S_mo_338182.Pf

theorem OMA.solution : type_of% @OMA.S_mo_338182.main := OMA.S_mo_338182.Pf.main'
