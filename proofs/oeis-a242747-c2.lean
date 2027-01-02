import OMAStatements.S_oeis_a242747_c2
import Mathlib

/-
Route. At n = 8 the value k = 40312 = 8! - 8 is valid (8! divides 40312! and 8!), and no k > 40312
is valid: this is the argument of the earlier proof of oeis-a242747 (Michael Siebert, shortened by
V16-git and murkspi). If m = k + 8 > 8! is composite then m divides k!, hence m divides 8!, too
small; if m is prime, Wilson's theorem gives that m divides 40320 * 5040 + 1 = 11 * 73 * 83 * 3049,
too small again. So 40312 is the last value, while 40312 + 8 = 40320 is not prime, and it cannot be
the least prime factor of 40312!/8! + 1, which is a prime since that number is not 1.
-/

namespace OMA.P_oeis_a242747_c2

open Nat

lemma mul_dvd_fact {a b k : ℕ} (ha : 0 < a) (hab : a < b) (hbk : b ≤ k) : a * b ∣ k ! := by
  have := Nat.mul_dvd_mul_left b (Nat.dvd_factorial ha (by omega : a ≤ b - 1))
  rw [Nat.mul_factorial_pred (by omega), mul_comm] at this
  exact this.trans (Nat.factorial_dvd_factorial hbk)

lemma composite_dvd {k : ℕ} (hk : 40312 < k) (hp : ¬ (k + 8).Prime) : (k + 8) ∣ k ! := by
  set m := k + 8 with hm
  have hm0 : 0 < m := by omega
  have hsq := Nat.minFac_sq_le_self hm0 hp
  set a := m.minFac with ha
  have ha1 : m ≠ 1 := by omega
  have hapr : a.Prime := Nat.minFac_prime ha1
  have ha2 := hapr.two_le
  have hdvd : a ∣ m := Nat.minFac_dvd m
  obtain ⟨b, hb⟩ := hdvd
  have hab : a ≤ b := by nlinarith
  have ha200 : 200 < b := by nlinarith
  rcases lt_or_eq_of_le hab with h | h
  · rw [hb]
    apply mul_dvd_fact (by omega) h
    nlinarith
  · subst h
    have h2 : a * (2 * a) ∣ k ! := mul_dvd_fact (by omega) (by omega) (by nlinarith)
    rw [hb]
    exact (Dvd.intro 2 (by ring)).trans h2

lemma prime_case {k : ℕ} (hk : 40312 < k) (hp : (k + 8).Prime) (hv : (k + 8) ∣ k ! + 8 !) :
    False := by
  have := Fact.mk hp
  have hw := @ZMod.wilsons_lemma (k + 8) _
  rw [show k + 8 - 1 = k + 7 by omega] at hw
  simp only [Nat.factorial_succ] at hw
  push_cast at hw
  have hz : ((k + 8 : ℕ) : ZMod (k + 8)) = 0 := ZMod.natCast_self _
  norm_num at hv
  have hv' : ((k ! + 40320 : ℕ) : ZMod (k + 8)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hv
  push_cast at hz hv'
  have hk8 : (k : ZMod (k + 8)) = -8 := by linear_combination hz
  rw [hk8] at hw
  have hN : ((203212801 : ℕ) : ZMod (k + 8)) = 0 := by
    push_cast
    linear_combination (5040 : ZMod (k + 8)) * hv' + hw
  rw [ZMod.natCast_eq_zero_iff, show (203212801 : ℕ) = 11 * 73 * 83 * 3049 by norm_num] at hN
  simp only [hp.dvd_mul] at hN
  rcases hN with ((h | h) | h) | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega

lemma no_large (k : ℕ) (hk : 40312 < k) : ¬ (k + 8) ∣ k ! + 8 ! := by
  intro hv
  by_cases hp : (k + 8).Prime
  · exact prime_case hk hp hv
  · have h1 := composite_dvd hk hp
    have h2 : (k + 8) ∣ 8 ! := (Nat.dvd_add_right h1).mp hv
    have h3 := Nat.le_of_dvd (Nat.factorial_pos 8) h2
    norm_num at h3
    omega

lemma fact8 : (8 : ℕ) ! = 40320 := by decide

lemma valid_last : OMA.S_oeis_a242747_c2.Valid 8 40312 := by
  unfold OMA.S_oeis_a242747_c2.Valid
  have h : (40312 + 8 : ℕ) = 8 ! := by rw [fact8]
  rw [h]
  exact dvd_add (Nat.factorial_dvd_factorial (by norm_num)) dvd_rfl

lemma last (j : ℕ) (hj : OMA.S_oeis_a242747_c2.Valid 8 j) : j ≤ 40312 := by
  by_contra hlt
  exact no_large j (by omega) hj

lemma not_prime_40320 : ¬ (40312 + 8 : ℕ).Prime := by norm_num

lemma minFac_ne : Nat.minFac ((40312 : ℕ) ! / (8 : ℕ) ! + 1) ≠ 40312 + 8 := by
  intro h
  have hpos : 0 < (40312 : ℕ) ! / (8 : ℕ) ! :=
    Nat.div_pos (Nat.factorial_le (by norm_num)) (Nat.factorial_pos 8)
  have hne : (40312 : ℕ) ! / (8 : ℕ) ! + 1 ≠ 1 := by omega
  have hpr := Nat.minFac_prime hne
  rw [h] at hpr
  exact not_prime_40320 hpr

end OMA.P_oeis_a242747_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a242747_c2.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact OMA.P_oeis_a242747_c2.not_prime_40320
      (h 8 (by norm_num) 40312 OMA.P_oeis_a242747_c2.valid_last OMA.P_oeis_a242747_c2.last)
  · exact OMA.P_oeis_a242747_c2.minFac_ne
      (h 8 (by norm_num) 40312 OMA.P_oeis_a242747_c2.valid_last OMA.P_oeis_a242747_c2.last)
