import OMAStatements.S_mo_278600_c2
import Mathlib

namespace MO278600C2

open Polynomial OMA.S_mo_278600_c2

theorem mem_iff (n : ℕ) (a b : ℤ[X]) :
    cls n b ∈ Ideal.span {cls n a} ↔ ∃ p q : ℤ[X], p * a + q * X ^ (n + 1) = b := by
  have h : Ideal.span {cls n a} = (Ideal.span {a}).map (Ideal.Quotient.mk (trunc n)) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [h, Ideal.mem_quotient_iff_mem_sup, trunc, ← Ideal.span_insert, Ideal.mem_span_pair]

/-- Coefficient `j` of `p * (C e * X^2) + q * X^(n+1)` for `j ≤ n`. -/
theorem coeff_comb (n j : ℕ) (hj : j ≤ n) (e : ℤ) (p q : ℤ[X]) :
    (p * (C e * X ^ 2) + q * X ^ (n + 1)).coeff j =
      if 2 ≤ j then p.coeff (j - 2) * e else 0 := by
  rw [coeff_add, ← mul_assoc, coeff_mul_X_pow', coeff_mul_X_pow', coeff_mul_C]
  have : ¬ (n + 1 ≤ j) := by omega
  simp only [this, if_false, add_zero]

theorem coeff_lhs (m : ℤ) (j : ℕ) : (C m * X ^ j).coeff j = m := by
  rw [coeff_C_mul, coeff_X_pow_self, mul_one]

end MO278600C2

open Polynomial OMA.S_mo_278600_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_278600_c2.main := by
  intro n k l m j hj
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · rw [MO278600C2.mem_iff]
    constructor
    · rintro ⟨p, q, hpq⟩
      have := congrArg (fun f => f.coeff j) hpq
      rw [MO278600C2.coeff_comb n j hj, MO278600C2.coeff_lhs, if_pos h2] at this
      exact ⟨p.coeff (j - 2), by rw [← this, mul_comm]⟩
    · rintro ⟨c, rfl⟩
      refine ⟨C c * X ^ (j - 2), 0, ?_⟩
      have hx : (X : ℤ[X]) ^ j = X ^ (j - 2) * X ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [zero_mul, add_zero, hx]
      simp only [C_mul]
      ring
  · rw [MO278600C2.mem_iff]
    constructor
    · rintro ⟨p, q, hpq⟩
      have := congrArg (fun f => f.coeff j) hpq
      rw [MO278600C2.coeff_comb n j hj, MO278600C2.coeff_lhs, if_neg (by omega)] at this
      exact this.symm
    · rintro rfl
      exact ⟨0, 0, by simp⟩
