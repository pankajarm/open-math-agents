import OMAStatements.S_mse_3563821_c2
import Mathlib

namespace W3563821
open OMA.S_mse_3563821_c2 ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma geom4 (q : ℕ) (hq : q % 4 = 3) (b : ℕ) : 4 ∣ ∑ j ∈ Finset.range (2 * b), q ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show 2 * (b + 1) = 2 * b + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    rw [pow_succ, ← mul_one_add]
    exact dvd_mul_of_dvd_right (by omega) _

private lemma qpart (n : ℕ) (hn : IsOddPerfect n) (q : ℕ) (hq : q.Prime) (h4 : q % 4 = 3) (hd : q ∣ n) :
    Even (n.factorization q) ∧ q ^ 2 ∣ n := by
  obtain ⟨hodd, hs⟩ := hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
  set a := n.factorization q with ha
  have hcop : Nat.Coprime (q ^ a) (n / q ^ a) := (Nat.coprime_ordCompl hq hn0).pow_left a
  have hsplit : σ 1 n = σ 1 (q ^ a) * σ 1 (n / q ^ a) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hev : Even a := by
    by_contra hne
    obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.mp hne
    have h4 : 4 ∣ σ 1 (q ^ a) := by
      rw [sigma_one_apply_prime_pow hq, show a + 1 = 2 * (c + 1) by omega]
      exact geom4 q h4 _
    have : 4 ∣ 2 * n := hs ▸ hsplit ▸ dvd_mul_of_dvd_left h4 _
    obtain ⟨k, hk⟩ := hodd
    omega
  refine ⟨hev, ?_⟩
  have hpos : 0 < a := hq.factorization_pos_of_dvd hn0 hd
  obtain ⟨c, hc⟩ := hev
  exact (pow_dvd_pow q (by omega : 2 ≤ a)).trans (Nat.ordProj_dvd n q)

private lemma abund (n d : ℕ) (hn0 : n ≠ 0) (hd : d ∣ n) : n / d * σ 1 d ≤ σ 1 n := by
  obtain ⟨t, rfl⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hn0
  have ht0 : t ≠ 0 := by rintro rfl; simp at hn0
  rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hd0), sigma_one_apply, sigma_one_apply,
    Finset.mul_sum]
  have hinj : Set.InjOn (fun e => t * e) (d.divisors : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ht0) h
  have := Finset.sum_image (f := fun x : ℕ => x) hinj
  rw [← this]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  rw [Nat.mem_divisors] at he ⊢
  exact ⟨by rw [mul_comm d t]; exact mul_dvd_mul_left t he.1, hn0⟩

private lemma sig2205 : σ 1 2205 = 4446 := by
  have h1 : σ 1 (3 ^ 2 * 5 * 7 ^ 2) = σ 1 (3 ^ 2) * σ 1 5 * σ 1 (7 ^ 2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
  have h5 : σ 1 5 = 6 := by
    rw [show (5 : ℕ) = 5 ^ 1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]
    simp [Finset.sum_range_succ]
  rw [show (2205 : ℕ) = 3 ^ 2 * 5 * 7 ^ 2 by norm_num, h1, h5,
    sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num)]
  simp [Finset.sum_range_succ]

end W3563821

open W3563821 in
theorem OMA.solution : type_of% @OMA.S_mse_3563821_c2.main := by
  intro n hn
  refine ⟨fun q hq h4 hd => qpart n hn q hq h4 hd, ?_⟩
  intro h105
  have hn0 : n ≠ 0 := by rintro rfl; simp [OMA.S_mse_3563821_c2.IsOddPerfect] at hn
  have h9 := (qpart n hn 3 Nat.prime_three rfl (dvd_trans (by norm_num) h105)).2
  have h49 := (qpart n hn 7 (by norm_num) rfl (dvd_trans (by norm_num) h105)).2
  have h5 : 5 ∣ n := dvd_trans (by norm_num) h105
  have h45 : 45 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 9 5 by norm_num) (by simpa using h9) h5
  have hd : 2205 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 45 49 by norm_num) h45
    (by simpa using h49)
  have hab := abund n 2205 hn0 hd
  rw [sig2205, hn.2] at hab
  obtain ⟨t, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left t (by norm_num)] at hab
  omega
