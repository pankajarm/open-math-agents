import OMAStatements.S_mo_429988_c2
import Mathlib

namespace W14Q
open OMA.S_mo_429988_c2 Finset

lemma run_bound {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : 1 ≤ n) (h : PrimeRun a b n) :
    n ≤ orderOf (b : ZMod (a + b)) ∧ n < a + b := by
  have hq : (a + b).Prime := by simpa using h 1 le_rfl hn
  have : Fact (a + b).Prime := ⟨hq⟩
  have hb0 : (b : ZMod (a + b)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  set d := orderOf (b : ZMod (a + b)) with hd
  have hdvd : d ∣ a + b - 1 := ZMod.orderOf_dvd_card_sub_one hb0
  have hd1 : d ≤ a + b - 1 := Nat.le_of_dvd (by omega) hdvd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : n ≤ d := by
    by_contra hc
    have hp := h (d + 1) (by omega) (by omega)
    have h1 : (a + b) ∣ a + b ^ (d + 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [pow_succ, hd, pow_orderOf_eq_one, one_mul]
      exact_mod_cast ZMod.natCast_self (a + b)
    have h2 := (Nat.prime_dvd_prime_iff_eq hq hp).1 h1
    have h3 : b ^ 1 < b ^ (d + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [pow_one] at h3
    omega
  exact ⟨hle, by omega⟩

/-- The product of the primes `≤ M` that do not divide `c`. -/
def P (c M : ℕ) : ℕ := ∏ p ∈ (range (M + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ c), p

lemma dvd_P {c M p : ℕ} (hp : p.Prime) (hM : p ≤ M) : p ∣ P c M ↔ ¬ p ∣ c := by
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).1 h
    rw [mem_filter] at hq
    rw [(Nat.prime_dvd_prime_iff_eq hp hq.2.1).1 hpq]
    exact hq.2.2
  · intro h
    exact dvd_prod_of_mem (fun p => p) (mem_filter.2 ⟨mem_range.2 (by omega), hp, h⟩)

lemma P_ne (c M : ℕ) : P c M ≠ 0 := prod_ne_zero_iff.2 fun p hp => (mem_filter.1 hp).2.1.ne_zero

/-- Every `c ≥ 2` has a partner `m ≥ 2` of the other parity such that each prime `≤ N` divides exactly one of them. -/
lemma partner (c N : ℕ) (hc : 2 ≤ c) :
    ∃ m, 2 ≤ m ∧ m % 2 ≠ c % 2 ∧ ∀ p, p.Prime → p ≤ N → (p ∣ m ↔ ¬ p ∣ c) := by
  obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (c + 1)
  have hqc : ¬ q ∣ c := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  refine ⟨P c (N + q), ?_, ?_, fun p hp hpN => dvd_P hp (by omega)⟩
  · have h1 : q ∣ P c (N + q) := (dvd_P hq (by omega)).2 hqc
    exact hq.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (P_ne _ _)) h1)
  · have h2 := dvd_P (c := c) (M := N + q) Nat.prime_two (by have := hq.two_le; omega)
    omega

lemma noSmall {a b N : ℕ} (h : ∀ p, p.Prime → p ≤ N → (p ∣ a ↔ ¬ p ∣ b)) : NoSmallPrime a b N := by
  intro k hk p hp hpN hd
  have h1 := h p hp hpN
  by_cases hb : p ∣ b
  · have : p ∣ b ^ k := dvd_pow hb (by omega)
    exact h1.1 ((Nat.dvd_add_left this).1 hd) hb
  · exact hb (hp.dvd_of_dvd_pow ((Nat.dvd_add_right (h1.2 hb)).1 hd))

end W14Q

open W14Q in
theorem OMA.solution : type_of% @OMA.S_mo_429988_c2.main := by
  refine ⟨fun a b n ha hb hn h => run_bound ha hb hn h, fun b N hb => ?_, fun a N ha => ?_⟩
  · obtain ⟨a, ha, hpar, h⟩ := partner b N hb
    exact ⟨a, ha, hpar, noSmall h⟩
  · obtain ⟨b, hb, hpar, h⟩ := partner a N ha
    refine ⟨b, hb, hpar, noSmall fun p hp hpN => ?_⟩
    have := h p hp hpN
    tauto
