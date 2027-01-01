import OMAStatements.S_mo_36738_c2
import Mathlib

namespace P36738

open OMA.S_mo_36738_c2

lemma omega_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : Omega (m * n) = Omega m + Omega n :=
  ArithmeticFunction.cardFactors_mul hm hn

lemma omega_prime {p : ℕ} (hp : p.Prime) : Omega p = 1 := by
  simp [Omega, Nat.primeFactorsList_prime hp]

lemma omega_le_one_iff {m : ℕ} (hm : m ≠ 0) : Omega m ≤ 1 ↔ m = 1 ∨ m.Prime := by
  constructor
  · intro h
    rcases Nat.lt_or_ge (Omega m) 1 with h0 | h1
    · left
      have h0' : m.primeFactorsList = [] := by
        have : Omega m = 0 := by omega
        simpa [Omega, List.length_eq_zero_iff] using this
      rcases (Nat.primeFactorsList_eq_nil m).1 h0' with rfl | rfl
      · exact absurd rfl hm
      · rfl
    · right
      have : Omega m = 1 := le_antisymm h h1
      exact ArithmeticFunction.cardFactors_eq_one_iff_prime.1 this
  · rintro (rfl | hp)
    · simp [Omega]
    · simp [omega_prime hp]

/-- The key fact: if every prime factor of `n` is larger than the cube root of `n`, then `n` has at
most two prime factors, since three of them would already multiply past `n`. -/
lemma key {n : ℕ} (hn : 2 ≤ n) (h : ∀ p : ℕ, p.Prime → p ∣ n → n < p ^ 3) : Omega n ≤ 2 := by
  by_contra hc
  have hc' : 3 ≤ n.primeFactorsList.length := by
    simp only [Omega, not_le] at hc
    omega
  have hn0 : n ≠ 0 := by omega
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hlt : n < n.minFac ^ 3 := h _ hmp (Nat.minFac_dvd n)
  have hprodeq : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn0
  rcases hl : n.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · rw [hl] at hc'; simp at hc'
  · rw [hl] at hc'; simp at hc'
  · rw [hl] at hc'; simp at hc'
  · have hprod : a * (b * (c * t.prod)) = n := by
      rw [hl, List.prod_cons, List.prod_cons, List.prod_cons] at hprodeq
      exact hprodeq
    have hma : n.minFac ≤ a := by
      have hmem : a ∈ n.primeFactorsList := by rw [hl]; simp
      exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hmem).two_le
        (Nat.dvd_of_mem_primeFactorsList hmem)
    have hmb : n.minFac ≤ b := by
      have hmem : b ∈ n.primeFactorsList := by rw [hl]; simp
      exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hmem).two_le
        (Nat.dvd_of_mem_primeFactorsList hmem)
    have hmc : n.minFac ≤ c := by
      have hmem : c ∈ n.primeFactorsList := by rw [hl]; simp
      exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hmem).two_le
        (Nat.dvd_of_mem_primeFactorsList hmem)
    have ht : 0 < t.prod := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [h0, mul_zero, mul_zero, mul_zero] at hprod
      omega
    have hle : n.minFac ^ 3 ≤ n := by
      calc n.minFac ^ 3 = n.minFac * n.minFac * n.minFac := by ring
        _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul hma hmb) hmc
        _ ≤ a * b * c * t.prod := Nat.le_mul_of_pos_right _ ht
        _ = a * (b * (c * t.prod)) := by ring
        _ = n := hprod
    omega

/-- Dividing by the least prime factor: `n` has at most two prime factors exactly when the quotient
is `1` or prime. -/
lemma branch {n : ℕ} (hn : 2 ≤ n) :
    Omega n ≤ 2 ↔ (n / n.minFac = 1 ∨ (n / n.minFac).Prime) := by
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hk : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hq0 : n / n.minFac ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    omega
  have hsplit : Omega n = 1 + Omega (n / n.minFac) := by
    calc Omega n = Omega (n.minFac * (n / n.minFac)) := by rw [hk]
      _ = Omega n.minFac + Omega (n / n.minFac) := omega_mul hmp.ne_zero hq0
      _ = 1 + Omega (n / n.minFac) := by rw [omega_prime hmp]
  rw [hsplit]
  rw [show (1 + Omega (n / n.minFac) ≤ 2) ↔ Omega (n / n.minFac) ≤ 1 by omega]
  exact omega_le_one_iff hq0

end P36738

open P36738 OMA.S_mo_36738_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_36738_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    have hnone : hasSmallFactor n = false → Omega n ≤ 2 := by
      intro hf
      refine key hn fun p hp hpd => ?_
      have hmem : p ∈ Finset.Icc 2 n :=
        Finset.mem_Icc.2 ⟨hp.two_le, Nat.le_of_dvd (by omega) hpd⟩
      have : ¬ ∃ p ∈ Finset.Icc 2 n, p ^ 3 ≤ n ∧ p ∣ n := by
        simpa [hasSmallFactor] using hf
      by_contra hle
      exact this ⟨p, hmem, by omega, hpd⟩
    unfold almostPrimeTest
    cases hs : hasSmallFactor n with
    | false => simp [hnone hs]
    | true => simpa using (branch hn).symm
  · intro n hn hs
    have : ∃ p ∈ Finset.Icc 2 n, p ^ 3 ≤ n ∧ p ∣ n := by
      simpa [hasSmallFactor] using hs
    obtain ⟨p, hmem, hp3, hpd⟩ := this
    have h2 : 2 ≤ p := (Finset.mem_Icc.1 hmem).1
    have : n.minFac ≤ p := Nat.minFac_le_of_dvd h2 hpd
    exact le_trans (Nat.pow_le_pow_left this 3) hp3
  · intro n hn h
    exact key hn h
  · intro p hp
    constructor
    · have h1 : Omega (p * p) = 2 := by
        rw [omega_mul hp.ne_zero hp.ne_zero, omega_prime hp]
      have h2 : Omega (p * p * p) = 3 := by
        rw [omega_mul (Nat.mul_ne_zero hp.ne_zero hp.ne_zero) hp.ne_zero, h1, omega_prime hp]
      rw [show p ^ 3 = p * p * p by ring]
      exact h2
    · intro q hq hqd
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)
      simp [this]
