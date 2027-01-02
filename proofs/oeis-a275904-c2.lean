import OMAStatements.S_oeis_a275904_c2
import Mathlib

open OMA.S_oeis_a275904_c2 Polynomial

namespace P_oeis_a275904_c2

theorem sinf_eq (S : PowerSeries ℚ) (R P0 : ℚ[X]) (hR : R ≠ 0)
    (hS : S * (R : PowerSeries ℚ) = (P0 : PowerSeries ℚ)) (hc : IsCoprime R P0) :
    sInf {d : ℕ | ∃ Q P : ℚ[X], Q ≠ 0 ∧ Q.natDegree = d ∧
      S * (Q : PowerSeries ℚ) = (P : PowerSeries ℚ)} = R.natDegree := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨R, P0, hR, rfl, hS⟩
  · refine le_csInf ⟨R.natDegree, ?_⟩ ?_
    · exact ⟨R, P0, hR, rfl, hS⟩
    rintro d ⟨Q, P, hQ, rfl, hSQ⟩
    have h1 : ((P0 * Q : ℚ[X]) : PowerSeries ℚ) = ((P * R : ℚ[X]) : PowerSeries ℚ) := by
      rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hS, ← hSQ]
      ring
    have h2 : P0 * Q = P * R := Polynomial.coe_inj.mp h1
    have hdvd : R ∣ P0 * Q := ⟨P, by rw [h2, mul_comm]⟩
    have : R ∣ Q := hc.dvd_of_dvd_mul_left hdvd
    exact Polynomial.natDegree_le_of_dvd this hQ

theorem T11 (k : ℕ) : step^[k] (1, 1) = (1, 1) := by
  apply Function.iterate_fixed
  simp [step]

theorem T23 (k : ℕ) : step^[k] (2, 3) = ((k : ℤ) + 2, (k : ℤ) + 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [step, Prod.mk.injEq]
    refine ⟨by push_cast; ring, ?_⟩
    rw [Int.floor_eq_iff]
    have hk : (0 : ℚ) < (k : ℚ) + 2 := by positivity
    push_cast
    constructor
    · rw [le_div_iff₀ (by exact_mod_cast hk)]
      nlinarith
    · rw [div_lt_iff₀ (by exact_mod_cast hk)]
      nlinarith

theorem ser1 : PowerSeries.mk (fun _ : ℕ => (1 : ℚ)) * (((X - C 1 : ℚ[X])) : PowerSeries ℚ) =
    ((C (-1) : ℚ[X]) : PowerSeries ℚ) := by
  rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  ext m
  rw [mul_sub, map_sub, PowerSeries.coeff_mul_C]
  rcases m with _ | m
  · simp
  · simp [PowerSeries.coeff_succ_mul_X]

theorem ser2 : PowerSeries.mk (fun k : ℕ => (k : ℚ) + 2) * (((X - C 1) ^ 2 : ℚ[X]) : PowerSeries ℚ) =
    ((C 2 - X : ℚ[X]) : PowerSeries ℚ) := by
  rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_X,
    Polynomial.coe_C, Polynomial.coe_C]
  ext m
  have e : (PowerSeries.X - PowerSeries.C (1 : ℚ)) ^ 2 =
      PowerSeries.X ^ 2 - PowerSeries.C (2 : ℚ) * PowerSeries.X + PowerSeries.C (1 : ℚ) := by
    rw [sub_sq, map_one, one_pow, mul_one, map_ofNat]
  rw [e, mul_add, mul_sub, map_add, map_sub, PowerSeries.coeff_mul_X_pow', ← mul_assoc,
    mul_comm _ (PowerSeries.C (2 : ℚ)), mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_C]
  rcases m with _ | _ | m
  · simp
  · simp [PowerSeries.coeff_succ_mul_X]
    norm_num
  · simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_X]
    ring

end P_oeis_a275904_c2

open P_oeis_a275904_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275904_c2.main := by
  have h1 : ∀ k : ℕ, pisotT 1 1 k = 1 := fun k => by simp [pisotT, T11]
  have h2 : ∀ k : ℕ, pisotT 2 3 k = (k : ℤ) + 2 := fun k => by simp [pisotT, T23]
  refine ⟨h1, ?_, h2, ?_, ?_⟩
  · unfold a
    have hs : PowerSeries.mk (fun k => (pisotT ((1 : ℕ) : ℤ) ((1 ^ 2 - 1 + 1 : ℕ) : ℤ) k : ℚ)) =
        PowerSeries.mk (fun _ : ℕ => (1 : ℚ)) := by
      ext k; simp [h1]
    rw [hs, sinf_eq _ (X - C 1) (C (-1)) (X_sub_C_ne_zero 1) ser1]
    · exact natDegree_X_sub_C 1
    · exact ⟨0, -1, by simp⟩
  · unfold a
    have hs : PowerSeries.mk (fun k => (pisotT ((2 : ℕ) : ℤ) ((2 ^ 2 - 2 + 1 : ℕ) : ℤ) k : ℚ)) =
        PowerSeries.mk (fun k : ℕ => (k : ℚ) + 2) := by
      ext k; simp [h2]
    rw [hs, sinf_eq _ ((X - C 1) ^ 2) (C 2 - X) (pow_ne_zero 2 (X_sub_C_ne_zero 1)) ser2]
    · rw [natDegree_pow, natDegree_X_sub_C]
    · apply IsCoprime.pow_left
      refine ⟨1, 1, ?_⟩
      rw [one_mul, one_mul, sub_add_sub_cancel', ← C_sub]
      norm_num
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [pisotT, Function.iterate_succ_apply', Function.iterate_zero, id, step]
      norm_num
    · simp only [pisotT, Function.iterate_succ_apply', Function.iterate_zero, id, step]
      norm_num
