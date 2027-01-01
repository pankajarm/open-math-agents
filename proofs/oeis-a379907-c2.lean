import OMAStatements.S_oeis_a379907_c2
import Mathlib

/-
Route. Conjecture 1: write v = X * w. Then v(f) * q = w(f) * (f * q) = X * w(f), so the left side is
[t^(n-k)] g * (u * w^k)(f). Splitting h = u * w^k at degree n - k + 1 (the tail is X^(n-k+1) times a
series, and its substitution is divisible by f^(n-k+1), so by X^(n-k+1)) gives
[t^m] g * h(f) = Sum_{i <= m} [t^i] h * [t^m] (g * f^i), and [t^(k+i)] u * v^k = [t^i] u * w^k.
Conjecture 2: the proof of the earlier edition oeis-a379907 as merged upstream (first proof by @xor2k,
pull request 39097), copied with credit.
-/

namespace OMA.P_oeis_a379907_c2

open Finset PowerSeries OMA.S_oeis_a379907_c2

theorem coeff_mul_subst {K : Type} [Field K] (g f h : K⟦X⟧) (hf : constantCoeff f = 0) (m : ℕ) :
    coeff m (g * h.subst f) = ∑ i ∈ range (m + 1), coeff i h * coeff m (g * f ^ i) := by
  have ha : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  obtain ⟨f1, hf1⟩ := X_dvd_iff.mpr hf
  have hs : h.subst f = f ^ (m + 1) * (mk fun i => coeff (i + (m + 1)) h).subst f +
      ∑ i ∈ range (m + 1), (trunc (m + 1) h).coeff i • f ^ i := by
    conv_lhs => rw [eq_X_pow_mul_shift_add_trunc (m + 1) h]
    rw [subst_add ha, subst_mul ha, subst_pow ha, subst_X ha, subst_coe ha,
      Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt h m)]
  rw [hs, mul_add, map_add]
  generalize (mk fun i => coeff (i + (m + 1)) h).subst f = S
  have hp : f ^ (m + 1) = X ^ (m + 1) * f1 ^ (m + 1) := by rw [hf1, mul_pow]
  have h0 : coeff m (g * (f ^ (m + 1) * S)) = 0 := by
    rw [hp, show g * (X ^ (m + 1) * f1 ^ (m + 1) * S) = X ^ (m + 1) * (g * f1 ^ (m + 1) * S) by ring,
      coeff_X_pow_mul', if_neg (by omega)]
  rw [h0, zero_add, mul_sum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [mul_smul_comm, coeff_smul, coeff_trunc, if_pos hi, smul_eq_mul]

theorem riordan (K : Type) [Field K] (g f u v : K⟦X⟧) (hf : constantCoeff f = 0)
    (hv : constantCoeff v = 0) (q : K⟦X⟧) (hq : f * q = X) (n k : ℕ) (hkn : k ≤ n) :
    coeff n (g * u.subst f * (v.subst f * q) ^ k) =
      ∑ i ∈ range (n - k + 1), R g f (n - k) i * R u v (k + i) k := by
  have ha : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  obtain ⟨w, hw⟩ := X_dvd_iff.mpr hv
  have e1 : g * u.subst f * (v.subst f * q) ^ k = X ^ k * (g * (u * w ^ k).subst f) := by
    rw [hw, subst_mul ha, subst_mul ha, subst_pow ha, subst_X ha,
      show f * w.subst f * q = w.subst f * (f * q) by ring, hq]
    ring
  rw [e1, coeff_X_pow_mul', if_pos hkn, coeff_mul_subst g f _ hf]
  refine sum_congr rfl fun i _ => ?_
  rw [R, R, hw, mul_pow, show u * (X ^ k * w ^ k) = X ^ k * (u * w ^ k) by ring, coeff_X_pow_mul',
    if_pos (by omega), Nat.add_sub_cancel_left]
  ring


private def b (k i : ℕ) : ℚ := (Nat.choose (k + 2 * i) i : ℚ) * ((k : ℚ) + 1) / ((k : ℚ) + 1 + i)
private def U (m k : ℕ) : ℚ := ∑ i ∈ range (m + 1), (-1 : ℚ) ^ i * (Nat.choose m i : ℚ) * b k i

private lemma Teq (m k : ℕ) : T (k + m) k = (-1 : ℚ) ^ m * U m k := by
  rw [T, U, Nat.add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.mp hi)
  rw [Nat.add_sub_cancel_left, b, pow_add]; ring_nf; simp [← pow_mul]

private lemma Us (m k : ℕ) : U (m + 1) k - U m k = -∑ j ∈ range (m + 1), (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * b k (j + 1) := by
  have h1 : U (m + 1) k = ∑ j ∈ range (m + 1), (-1 : ℚ) ^ (j + 1) * (Nat.choose (m + 1) (j + 1) : ℚ) * b k (j + 1) + b k 0 := by
    unfold U; rw [sum_range_succ']; simp
  have h2 : U m k = ∑ j ∈ range (m + 1), (-1 : ℚ) ^ (j + 1) * (Nat.choose m (j + 1) : ℚ) * b k (j + 1) + b k 0 := by
    unfold U; rw [sum_range_succ', sum_range_succ]; simp
  rw [h1, h2, add_sub_add_right_eq_sub, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => by rw [Nat.choose_succ_succ]; push_cast; ring

private lemma brec (K j : ℕ) : b (K + 1) (j + 1) - b K (j + 1) = b (K + 2) j := by
  have h := Nat.choose_succ_right_eq (K + 2 * j + 2) j
  rw [show K + 2 * j + 2 - j = K + j + 2 by omega] at h
  have hc : (Nat.choose (K + 2 * j + 2) (j + 1) : ℚ) = (Nat.choose (K + 2 * j + 2) j : ℚ) * (K + j + 2) / (j + 1) := by
    rw [eq_div_iff (by positivity)]; exact_mod_cast h
  rw [b, b, b, show K + 1 + 2 * (j + 1) = K + 2 * j + 2 + 1 by ring, show K + 2 * (j + 1) = K + 2 * j + 2 by ring,
    show K + 2 + 2 * j = K + 2 * j + 2 by ring, Nat.choose_succ_succ]
  push_cast; rw [hc]; field_simp; ring

theorem rec4 : ∀ n k : ℕ, 2 ≤ k → k ≤ n →
    T n k = T n (k - 1) + T (n - 1) (k - 1) - T (n - 1) (k - 2) - T (n - 2) (k - 2) := fun n k hk hkn => by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [show K + 2 + m - 1 = K + 1 + m by omega, show K + 2 + m - 2 = K + m by omega,
    show K + 2 - 1 = K + 1 by omega, Nat.add_sub_cancel]
  have hU : U m (K + 2) = ∑ j ∈ range (m + 1), (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * b (K + 1) (j + 1)
      - ∑ j ∈ range (m + 1), (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) * b K (j + 1) := by
    rw [U, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by rw [← brec]; ring
  rw [Teq m (K + 2), Teq m (K + 1), Teq m K, show K + 2 + m = K + 1 + (m + 1) by ring,
    show K + 1 + m = K + (m + 1) by ring, Teq, Teq, hU, pow_succ]
  linear_combination ((-1 : ℚ) ^ m) * (Us m (K + 1) - Us m K)

end OMA.P_oeis_a379907_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a379907_c2.main :=
  ⟨fun K _ g f u v _ _ hf hv _ _ q hq n k hkn => OMA.P_oeis_a379907_c2.riordan K g f u v hf hv q hq n k hkn,
    OMA.P_oeis_a379907_c2.rec4⟩
