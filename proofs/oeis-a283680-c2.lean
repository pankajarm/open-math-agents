import OMAStatements.S_oeis_a283680_c2
import Mathlib

namespace F3A283680
open OMA.S_oeis_a283680_c2

theorem sq48 (p : ℕ) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    (p ^ 2 % 48 = 1 ∧ (p % 8 = 1 ∨ p % 8 = 7)) ∨ (p ^ 2 % 48 = 25 ∧ (p % 8 = 3 ∨ p % 8 = 5)) := by
  have e : p ^ 2 % 48 = (p % 48) ^ 2 % 48 := Nat.pow_mod p 2 48
  have e8 : p % 8 = p % 48 % 8 := (Nat.mod_mod_of_dvd p (by norm_num : 8 ∣ 48)).symm
  have e2 : p % 2 = p % 48 % 2 := (Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 48)).symm
  have e3 : p % 3 = p % 48 % 3 := (Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 48)).symm
  rw [e, e8]
  rw [e2] at h2
  rw [e3] at h3
  have hr : p % 48 < 48 := Nat.mod_lt _ (by norm_num)
  generalize p % 48 = r at *
  interval_cases r <;> simp_all

theorem odd_of_prime {p : ℕ} (hp : p.Prime) (h : 3 < p) : p % 2 = 1 ∧ p % 3 ≠ 0 := by
  constructor
  · rcases Nat.mod_two_eq_zero_or_one p with h0 | h0
    · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
    · exact h0
  · intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega

theorem pomerance (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq3 : 3 < q) (hqp : q < p) :
    24 ∣ p ^ 2 - q ^ 2 ∧ (Odd ((p ^ 2 - q ^ 2) / 24) ↔ p * q % 8 = 3 ∨ p * q % 8 = 5) := by
  obtain ⟨hp2, hp3⟩ := odd_of_prime hp (by omega)
  obtain ⟨hq2, hq3'⟩ := odd_of_prime hq hq3
  have hlt : q ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hqp two_ne_zero
  rw [Nat.odd_iff, Nat.mul_mod]
  rcases sq48 p hp2 hp3 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
    rcases sq48 q hq2 hq3' with ⟨h3, h4 | h4⟩ | ⟨h3, h4 | h4⟩ <;>
    rw [h2, h4] <;> norm_num <;> omega

theorem composite (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq3 : 3 < q) (hqp : q < p)
    (hd : 12 < p - q) : 1 < (p ^ 2 - q ^ 2) / 24 ∧ ¬ ((p ^ 2 - q ^ 2) / 24).Prime := by
  obtain ⟨hdiv, -⟩ := pomerance p q hp hq hq3 hqp
  obtain ⟨hp2, -⟩ := odd_of_prime hp (by omega)
  obtain ⟨hq2, -⟩ := odd_of_prime hq hq3
  obtain ⟨m, hm⟩ := hdiv
  rw [hm, Nat.mul_div_cancel_left m (by norm_num)]
  obtain ⟨A, hA⟩ : ∃ A, p - q = 2 * A := ⟨(p - q) / 2, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B, p + q = 2 * B := ⟨(p + q) / 2, by omega⟩
  have hA7 : 7 ≤ A := by omega
  have hAB : A < B := by omega
  have hfac : p ^ 2 - q ^ 2 = (p + q) * (p - q) := Nat.sq_sub_sq p q
  have h6 : 6 * m = A * B := by
    have : 4 * (6 * m) = 4 * (A * B) := by
      calc 4 * (6 * m) = 24 * m := by ring
        _ = (p + q) * (p - q) := by rw [← hm, hfac]
        _ = 4 * (A * B) := by rw [hA, hB]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
  have hAB56 : 56 ≤ A * B := by nlinarith
  refine ⟨by omega, fun hpr => ?_⟩
  have hm0 : 0 < m := by omega
  have hdvd : m ∣ A * B := ⟨6, by rw [← h6]; ring⟩
  rcases (Nat.Prime.dvd_mul hpr).mp hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : m * 6 = m * (k * B) := by rw [mul_comm m 6, h6, hk]; ring
    have h6' : 6 = k * B := Nat.eq_of_mul_eq_mul_left hm0 this
    have : B ∣ 6 := ⟨k, by rw [h6']; ring⟩
    have := Nat.le_of_dvd (by norm_num) this
    omega
  · have : m * 6 = m * (A * k) := by rw [mul_comm m 6, h6, hk]; ring
    have h6' : 6 = A * k := Nat.eq_of_mul_eq_mul_left hm0 this
    have : A ∣ 6 := ⟨k, h6'⟩
    have := Nat.le_of_dvd (by norm_num) this
    omega

theorem infinite_terms : {m : ℕ | P m}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hpN, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N + 30) (q := 24) (a := 19) (by norm_num) (by norm_num)
  have h19 : p % 24 = 19 := hmod
  have h7 : Nat.Prime 7 := by norm_num
  obtain ⟨hdiv, hodd⟩ := pomerance p 7 hp h7 (by norm_num) (by omega)
  obtain ⟨m, hm⟩ := hdiv
  have hm' : (p ^ 2 - 7 ^ 2) / 24 = m := by rw [hm, Nat.mul_div_cancel_left m (by norm_num)]
  refine ⟨m, ⟨?_, p, 7, hp, h7, by norm_num, by omega, hm⟩, ?_⟩
  · rw [← hm']
    apply hodd.mpr
    right
    omega
  · have h1 : 24 * p + 49 ≤ p ^ 2 := by nlinarith
    omega

theorem nth_bound (k : ℕ) : 2 * k + 1 ≤ Nat.nth P k := by
  have hinf : (Set.ofPred P).Infinite := infinite_terms
  induction k with
  | zero =>
    obtain ⟨⟨j, hj⟩, -⟩ := Nat.nth_mem_of_infinite hinf 0
    omega
  | succ j ih =>
    have hlt : Nat.nth P j < Nat.nth P (j + 1) := Nat.nth_strictMono hinf (Nat.lt_add_one j)
    obtain ⟨⟨u, hu⟩, -⟩ := Nat.nth_mem_of_infinite hinf j
    obtain ⟨⟨v, hv⟩, -⟩ := Nat.nth_mem_of_infinite hinf (j + 1)
    rw [hu] at ih hlt
    rw [hv] at hlt ⊢
    omega

theorem lower (n : ℕ) (hn : 1 ≤ n) : 2 * n - 1 ≤ a n := by
  have := nth_bound (n - 1)
  unfold a
  omega

end F3A283680

theorem OMA.solution : type_of% @OMA.S_oeis_a283680_c2.main :=
  ⟨F3A283680.pomerance, F3A283680.composite, F3A283680.infinite_terms, F3A283680.lower⟩
