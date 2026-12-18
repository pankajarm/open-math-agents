import OMAStatements.S_mo_85187
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_mo_85187

private lemma stripPrimeAux_dvd (p fuel n : Nat) : stripPrimeAux p fuel n ∣ n := by
  induction fuel generalizing n with
  | zero => exact dvd_refl n
  | succ fuel ih =>
    unfold stripPrimeAux
    split_ifs with h
    · have hdiv : n / p ∣ n := ⟨p, by
        have := Nat.div_add_mod n p
        rw [h.2.2, add_zero, mul_comm] at this
        exact this.symm⟩
      exact dvd_trans (ih (n / p)) hdiv
    · exact dvd_refl n

private lemma stripPrime_dvd (p n : Nat) : stripPrime p n ∣ n :=
  stripPrimeAux_dvd p n n

private lemma stripPrimes_dvd (S : List Nat) (n : Nat) : stripPrimes S n ∣ n := by
  induction S generalizing n with
  | nil => exact dvd_refl n
  | cons p S ih =>
    exact dvd_trans (ih (stripPrime p n)) (stripPrime_dvd p n)

private lemma stripPrimeAux_ne_zero (p fuel n : Nat) (hn : n ≠ 0) :
    stripPrimeAux p fuel n ≠ 0 := by
  induction fuel generalizing n with
  | zero => exact hn
  | succ fuel ih =>
    unfold stripPrimeAux
    split_ifs with h
    · apply ih
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mod_eq_zero h.2.2)) (by omega)
      omega
    · exact hn

private lemma stripPrimeAux_not_dvd (p fuel n : Nat) (hp : 2 ≤ p) (hn : n ≠ 0) (hle : n ≤ fuel) :
    ¬ (p ∣ stripPrimeAux p fuel n) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold stripPrimeAux
    split_ifs with h
    · apply ih (n / p)
      · have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mod_eq_zero h.2.2)) (by omega)
        omega
      · have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
        omega
    · intro hdvd
      apply h
      exact ⟨hp, hn, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma stripPrimes_ne_zero (S : List Nat) (n : Nat) (hn : n ≠ 0) :
    stripPrimes S n ≠ 0 := by
  induction S generalizing n with
  | nil => exact hn
  | cons p S ih =>
    exact ih (stripPrime p n) (stripPrimeAux_ne_zero p n n hn)

private lemma stripPrimes_not_dvd (S : List Nat) (n : Nat) (hn : n ≠ 0)
    (hS : ∀ p ∈ S, 2 ≤ p) : ∀ p ∈ S, ¬ (p ∣ stripPrimes S n) := by
  induction S generalizing n with
  | nil => intro p hp; cases hp
  | cons r S ih =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hpS
    · intro hdvd
      have hdvd' : p ∣ stripPrime p n := dvd_trans hdvd (stripPrimes_dvd S (stripPrime p n))
      exact stripPrimeAux_not_dvd p n n (hS p (by simp)) hn le_rfl hdvd'
    · exact ih (stripPrime r n) (stripPrimeAux_ne_zero r n n hn)
        (fun q hq => hS q (by simp [hq])) p hpS

private lemma isPrimeNat_eq_of_dvd {p q : Nat} (hp : IsPrimeNat p) (hq : IsPrimeNat q)
    (hdvd : q ∣ p) : q = p := by
  obtain ⟨k, hk⟩ := hdvd
  have hp2 : 2 ≤ p := hp.1
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hk; omega
  have h1 : p ∣ q ∨ p ∣ k := hp.2 q k ⟨1, by rw [hk, mul_one]⟩
  rcases h1 with hpq | hpk
  · exact Nat.dvd_antisymm ⟨k, hk⟩ hpq
  · have hle : p ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hpk
    have hmul : 2 * p ≤ q * k := Nat.mul_le_mul hq.1 hle
    omega

private lemma dvd_stripPrimeAux_of_ne (p q fuel n : Nat) (hp : IsPrimeNat p) (hq : IsPrimeNat q)
    (hne : q ≠ p) (hdvd : q ∣ n) : q ∣ stripPrimeAux p fuel n := by
  induction fuel generalizing n with
  | zero => exact hdvd
  | succ fuel ih =>
    unfold stripPrimeAux
    split_ifs with h
    · apply ih
      have hmul : p * (n / p) = n := by
        have := Nat.div_add_mod n p
        rw [h.2.2, add_zero] at this
        exact this
      rw [← hmul] at hdvd
      rcases hq.2 p (n / p) hdvd with hqp | hqdiv
      · exact absurd (isPrimeNat_eq_of_dvd hp hq hqp) hne
      · exact hqdiv
    · exact hdvd

private lemma soundness (S : List Nat) (n q : Nat)
    (hS : ∀ p ∈ S, IsPrimeNat p) (hq : IsPrimeNat q) (hdvd : q ∣ n)
    (h1 : stripPrimes S n = 1) : q ∈ S := by
  by_contra hnot
  have hq_dvd : q ∣ stripPrimes S n := by
    induction S generalizing n with
    | nil => exact hdvd
    | cons p S ih =>
      have hqp : q ≠ p := fun h => hnot (by simp [h])
      have hqnot : q ∉ S := fun h => hnot (by simp [h])
      have hq' : q ∣ stripPrime p n :=
        dvd_stripPrimeAux_of_ne p q n n (hS p (by simp)) hq hqp hdvd
      exact ih (stripPrime p n) (fun r hr => hS r (by simp [hr])) hq' h1 hqnot
  rw [h1] at hq_dvd
  have hle := Nat.le_of_dvd (by omega) hq_dvd
  have := hq.1
  omega

private lemma stripPrimeAux_zero (p fuel : Nat) : stripPrimeAux p fuel 0 = 0 := by
  cases fuel <;> simp [stripPrimeAux]

private lemma stripPrimes_zero (S : List Nat) : stripPrimes S 0 = 0 := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    change stripPrimes S (stripPrime p 0) = 0
    rw [stripPrime, stripPrimeAux_zero]
    exact ih

theorem OMA.solution : type_of% @OMA.S_mo_85187.main := by
  refine ⟨?_, ?_, ?_, stripPrimes_dvd, stripPrimes_not_dvd, soundness, ?_, ?_, ?_⟩
  · -- 1. Bezout discriminant identity
    intro A B x
    simp only [cubicVal, cubicDeriv, redDisc]
    ring
  · -- 2. Singular point mod m forces m | redDisc
    intro A B x m h1 h2
    have hid : (27 * B - 18 * A * x) * cubicVal A B x +
        (6 * A * x * x - 9 * B * x + 4 * A * A) * cubicDeriv A x = redDisc A B := by
      simp only [cubicVal, cubicDeriv, redDisc]
      ring
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    refine ⟨(27 * B - 18 * A * x) * a + (6 * A * x * x - 9 * B * x + 4 * A * A) * b, ?_⟩
    rw [← hid, ha, hb]
    ring
  · -- 3. Weierstrass scaling covariance
    intro A B u
    constructor <;> (simp only [weierstrassDisc, weierstrassC4, redDisc]; ring)
  · -- 7. stripPrimes S 1 = 1
    intro S
    induction S with
    | nil => rfl
    | cons p S ih =>
      change stripPrimes S (stripPrime p 1) = 1
      have h1 : stripPrime p 1 = 1 := by
        unfold stripPrime stripPrimeAux
        split_ifs with h
        · have : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
          omega
        · rfl
      rw [h1]
      exact ih
  · -- 8. Completeness: stripPrimes S (p * n) = 1
    intro S p n hpS hS h1
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, stripPrimes_zero] at h1
      omega
    have hp2 : 2 ≤ p := (hS p hpS).1
    have hpn0 : p * n ≠ 0 := Nat.mul_ne_zero (by omega) hn0
    have hres0 : stripPrimes S (p * n) ≠ 0 := stripPrimes_ne_zero S (p * n) hpn0
    by_contra hne1
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hq_nat : IsPrimeNat q := ⟨hq_prime.two_le, fun a b h => hq_prime.dvd_mul.mp h⟩
    have hq_pn : q ∣ p * n := dvd_trans hq_dvd (stripPrimes_dvd S (p * n))
    have hqS : q ∈ S := by
      rcases hq_prime.dvd_mul.mp hq_pn with hqp | hqn
      · have heq : q = p := isPrimeNat_eq_of_dvd (hS p hpS) hq_nat hqp
        rwa [heq]
      · exact soundness S n q hS hq_nat hqn h1
    exact stripPrimes_not_dvd S (p * n) hpn0 (fun r hr => (hS r hr).1) q hqS hq_dvd
  · -- 9. Concrete test on y^2 = x^3 - x
    refine ⟨by decide, by decide, by decide⟩
