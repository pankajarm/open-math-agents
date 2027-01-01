import OMAStatements.S_arxiv_2510_07939_c2
import Mathlib

namespace KB0P2510

open OMA.S_arxiv_2510_07939_c2

/-- `∑ (-1)^j C(N + j, j) Xʲ` is the inverse of `(1 + X)^(N + 1)`. -/
theorem inv_one_add_pow (K : Type) [Field K] (N : ℕ) :
    (PowerSeries.mk fun j => ((-1 : K) ^ j * (N + j).choose j)) *
      (1 + PowerSeries.X) ^ (N + 1) = 1 := by
  have h := congrArg (PowerSeries.rescale (-1 : K))
    (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S := K) (d := N))
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_neg_one_X, PowerSeries.rescale_mk,
    sub_neg_eq_add] at h
  convert h using 3
  funext j
  rw [Nat.choose_symm_add]

/-- Lemma 3.4 of Elmer and Kadr: `(-1)^j C(q - 1 - k + j, j) = C(k, j)` in characteristic `p`. -/
theorem lemma34 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n k j : ℕ)
    (hk : k < p ^ n) (hj : j ≤ k) :
    (-1 : K) ^ j * ((p ^ n - 1 - k + j).choose j : K) = (k.choose j : K) := by
  set N := p ^ n - 1 - k with hN
  have hq : N + 1 + k = p ^ n := by omega
  have hpoly : ((1 + Polynomial.X : Polynomial K)) ^ (p ^ n) = 1 + Polynomial.X ^ (p ^ n) := by
    rw [add_pow_char_pow, one_pow]
  have hps : (1 + PowerSeries.X : PowerSeries K) ^ (N + 1) * (1 + PowerSeries.X) ^ k =
      1 + PowerSeries.X ^ (p ^ n) := by
    rw [← pow_add, hq]
    have := congrArg (fun f : Polynomial K => (f : PowerSeries K)) hpoly
    simpa using this
  set A : PowerSeries K := PowerSeries.mk fun j => ((-1 : K) ^ j * (N + j).choose j) with hA
  have key : A * (1 + PowerSeries.X ^ (p ^ n)) = (1 + PowerSeries.X) ^ k := by
    rw [← hps, ← mul_assoc, inv_one_add_pow, one_mul]
  have hc := congrArg (PowerSeries.coeff j) key
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow', if_neg (by omega), add_zero,
    hA, PowerSeries.coeff_mk] at hc
  rw [hc]
  have e : (((1 + Polynomial.X : Polynomial K) ^ k : Polynomial K) : PowerSeries K) =
      (1 + PowerSeries.X) ^ k := by simp
  rw [← e, Polynomial.coeff_coe, add_comm, Polynomial.coeff_X_add_one_pow]

end KB0P2510

open OMA.S_arxiv_2510_07939_c2 KB0P2510 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_07939_c2.main := by
  intro p _ K _ _ n m α
  refine ⟨fun r c hr hc _ => ?_, fun r c hr hc => ?_⟩
  · unfold vEntry
    rw [if_neg (by omega)]
  · unfold vEntry sEntry
    by_cases hrc : r ≤ c
    · rw [if_pos (by omega), if_pos hrc]
      have e1 : p ^ n - 1 - r - (p ^ n - 1 - c) = c - r := by omega
      have e2 : p ^ n - 1 - r = p ^ n - 1 - c + (c - r) := by omega
      rw [e1, e2, Nat.choose_symm_add]
      have h34 := lemma34 p K n c (c - r) (by omega) (by omega)
      rw [neg_pow, ← mul_assoc, mul_comm _ ((-1 : K) ^ (c - r)), h34, Nat.choose_symm hrc]
    · rw [if_neg (by omega), if_neg hrc]
