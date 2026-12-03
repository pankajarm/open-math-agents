import OMAStatements.S_mo_202621
import Mathlib

namespace OMA.P202621

open MvPolynomial

abbrev R := MvPolynomial (Fin 2) ℚ

theorem y_prime : Prime (X 1 : R) := MvPolynomial.X_prime

theorem x_ne : (X 0 : R) ≠ 0 := MvPolynomial.X_prime.ne_zero

theorem y_ne : (X 1 : R) ≠ 0 := MvPolynomial.X_prime.ne_zero

theorem y_ndvd_x : ¬ (X 1 : R) ∣ X 0 := by
  rintro ⟨c, hc⟩
  have := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1:ℚ) else 0)) hc
  simp at this

theorem y_dvd_of (p : R) (k : ℕ) (h : (X 1 : R) ∣ p * X 0 ^ k) : (X 1 : R) ∣ p := by
  rcases y_prime.dvd_or_dvd h with h1 | h1
  · exact h1
  · exact absurd (y_prime.dvd_of_dvd_pow h1) y_ndvd_x

theorem part1 (p q : R) : p * X 0 ^ 2 + q * (X 0 * X 1) = 0 ↔
    ∃ r : R, p = r * X 1 ∧ q = -(r * X 0) := by
  constructor
  · intro h
    have h1 : X 0 * (p * X 0 + q * X 1) = 0 := by rw [← h]; ring
    have h2 : p * X 0 + q * X 1 = 0 := (mul_eq_zero.mp h1).resolve_left x_ne
    have h3 : (X 1 : R) ∣ p * X 0 ^ 1 := ⟨-q, by rw [pow_one]; linear_combination h2⟩
    obtain ⟨r, hr⟩ := y_dvd_of p 1 h3
    refine ⟨r, by rw [hr]; ring, ?_⟩
    have h4 : X 1 * (r * X 0 + q) = 0 := by rw [← h2, hr]; ring
    have h5 := (mul_eq_zero.mp h4).resolve_left y_ne
    linear_combination h5
  · rintro ⟨r, rfl, rfl⟩; ring

theorem part2 (p q : R) : p * X 0 ^ 2 + q * X 1 ^ 2 = 0 ↔
    ∃ r : R, p = r * X 1 ^ 2 ∧ q = -(r * X 0 ^ 2) := by
  constructor
  · intro h
    have h3 : (X 1 : R) ∣ p * X 0 ^ 2 := ⟨-(q * X 1), by linear_combination h⟩
    obtain ⟨p1, hp1⟩ := y_dvd_of p 2 h3
    have h4 : X 1 * (p1 * X 0 ^ 2 + q * X 1) = 0 := by rw [← h, hp1]; ring
    have h5 := (mul_eq_zero.mp h4).resolve_left y_ne
    have h6 : (X 1 : R) ∣ p1 * X 0 ^ 2 := ⟨-q, by linear_combination h5⟩
    obtain ⟨r, hr⟩ := y_dvd_of p1 2 h6
    refine ⟨r, by rw [hp1, hr]; ring, ?_⟩
    have h7 : X 1 * (r * X 0 ^ 2 + q) = 0 := by rw [← h5, hr]; ring
    have h8 := (mul_eq_zero.mp h7).resolve_left y_ne
    linear_combination h8
  · rintro ⟨r, rfl, rfl⟩; ring

end OMA.P202621

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  refine ⟨OMA.P202621.part1, OMA.P202621.part2, ?_, ?_⟩
  · refine ⟨X 1, -(X 0), OMA.P202621.y_ne, totalDegree_X _, ?_, by ring⟩
    rw [totalDegree_neg, totalDegree_X]
  · intro p q hp h
    obtain ⟨r, hr, -⟩ := (OMA.P202621.part2 p q).mp h
    have hr0 : r ≠ 0 := by rintro rfl; apply hp; rw [hr, zero_mul]
    rw [hr, totalDegree_mul_of_isDomain hr0 (pow_ne_zero _ OMA.P202621.y_ne), totalDegree_X_pow]
    omega
