import OMAStatements.S_mo_123122
import Mathlib

open Polynomial in
theorem OMA.mo123122_decomp (g : ℚ[X]) :
    ∃ A B : ℚ[X], g = A.comp (X ^ 2) + X * B.comp (X ^ 2) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, B, hAB⟩ := hp
    obtain ⟨C', D, hCD⟩ := hq
    refine ⟨A + C', B + D, ?_⟩
    rw [hAB, hCD, add_comp, add_comp]
    ring
  | monomial n c =>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · refine ⟨monomial k c, 0, ?_⟩
      rw [← expand_eq_comp_X_pow, expand_monomial]
      simp [mul_comm]
    · refine ⟨0, monomial k c, ?_⟩
      rw [zero_comp, zero_add, ← expand_eq_comp_X_pow, expand_monomial]
      rw [X_mul_monomial, show k * 2 + 1 = 2 * k + 1 by ring]

open Polynomial in
theorem OMA.mo123122_key (A B : ℚ[X]) :
    (A.comp (X ^ 2) + X * B.comp (X ^ 2)) * (A.comp (X ^ 2) + X * B.comp (X ^ 2)).comp (-X)
      = (A ^ 2 - X * B ^ 2).comp (X ^ 2) := by
  have h2 : ((X : ℚ[X]) ^ 2).comp (-X) = X ^ 2 := by
    simp [pow_comp]
  simp only [add_comp, mul_comp, comp_assoc, h2, X_comp, sub_comp, pow_comp]
  ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_123122.main := by
  intro f
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨A, B, rfl⟩ := OMA.mo123122_decomp g
    refine ⟨A, B, ?_⟩
    rw [OMA.mo123122_key] at hg
    apply expand_injective (R := ℚ) (show 0 < 2 by norm_num)
    rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow]
    exact hg
  · rintro ⟨a, b, rfl⟩
    exact ⟨a.comp (X ^ 2) + X * b.comp (X ^ 2), (OMA.mo123122_key a b).symm⟩
