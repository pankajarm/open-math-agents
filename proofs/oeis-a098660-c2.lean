import OMAStatements.S_oeis_a098660_c2
import Mathlib

namespace OMA.P_oeis_a098660_c2

open PowerSeries OMA.S_oeis_a098660_c2

/-- The square root squares to the radicand. -/
theorem S_sq : S * S = R := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  unfold S
  rw [← subst_mul hs, ← binomialSeries_add]
  have e : (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) := by norm_num
  rw [e, binomialSeries_nat, pow_one, subst_add hs, subst_X hs, ← coe_substAlgHom hs, map_one]
  ring

/-- The generating function plus one quarter. -/
noncomputable def U : PowerSeries ℚ :=
  (-1 + 8 * X ^ 2 + (1 + 4 * X) * S) * (4 - 32 * X ^ 2 : PowerSeries ℚ)⁻¹ + C (1 / 4 : ℚ)

theorem c4 : constantCoeff (4 : PowerSeries ℚ) = 4 := by
  rw [← map_ofNat (C (R := ℚ)) 4]; simp

theorem c32 : constantCoeff (32 : PowerSeries ℚ) = 32 := by
  rw [← map_ofNat (C (R := ℚ)) 32]; simp

theorem C4 : (C (1 / 4 : ℚ) : PowerSeries ℚ) * 4 = 1 := by
  rw [← map_ofNat (C (R := ℚ)) 4, ← map_mul]
  norm_num

theorem U_lin : 4 * R * U = (1 + 4 * X) * S := by
  have hc : constantCoeff (4 - 32 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    rw [map_sub, map_mul, map_pow, c4, c32]
    simp
  have hinv : (4 - 32 * X ^ 2 : PowerSeries ℚ)⁻¹ * (4 - 32 * X ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ hc
  unfold U R
  linear_combination (-1 + 8 * X ^ 2 + (1 + 4 * X) * S) * hinv + (1 - 8 * X ^ 2) * C4

theorem R_ne : R ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp [R] at this

theorem U_sq : 16 * R * (U * U) = (1 + 4 * X) ^ 2 := by
  have h := U_lin
  have h2 : R * (16 * R * (U * U)) = R * (1 + 4 * X) ^ 2 := by
    linear_combination (4 * R * U + (1 + 4 * X) * S) * h + (1 + 4 * X) ^ 2 * S_sq
  exact mul_left_cancel₀ R_ne h2

theorem U_ne : U ≠ 0 := by
  intro h
  have h2 := U_sq
  rw [h] at h2
  have := congrArg constantCoeff h2
  simp at this

/-- The first-order differential equation. -/
theorem U_ode : (1 + 4 * X) * (1 - 8 * X ^ 2) * d⁄dX ℚ U = (4 + 8 * X) * U := by
  have h := congrArg (d⁄dX ℚ) U_sq
  have hR : d⁄dX ℚ R = -(16 * X) := by
    unfold R
    have h8 : d⁄dX ℚ (8 : PowerSeries ℚ) = 0 := by
      rw [← map_ofNat (C (R := ℚ)) 8]; simp
    simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul, derivative_X, h8]
    push_cast
    ring
  have h16 : d⁄dX ℚ (16 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat (C (R := ℚ)) 16]; simp
  have h4 : d⁄dX ℚ (4 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat (C (R := ℚ)) 4]; simp
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_one_eq_zero,
    smul_eq_mul, nsmul_eq_mul, derivative_X, hR, h16, h4] at h
  push_cast at h
  have h3 : (32 * U) * ((1 + 4 * X) * (1 - 8 * X ^ 2) * d⁄dX ℚ U) = (32 * U) * ((4 + 8 * X) * U) := by
    have hsq := U_sq
    unfold R at hsq h
    linear_combination (1 + 4 * X) * h - 8 * hsq
  have h32 : (32 : PowerSeries ℚ) * U ≠ 0 := by
    apply mul_ne_zero _ U_ne
    intro h0
    have := congrArg constantCoeff h0
    rw [c32] at this
    norm_num at this
  exact mul_left_cancel₀ h32 h3

theorem a_eq (n : ℕ) : a n = coeff (n + 1) U := by
  unfold a U
  rw [map_add, coeff_C, if_neg (by omega), add_zero]

theorem coeff_ofNat_mul (q : ℕ) (f : PowerSeries ℚ) (k : ℕ) :
    coeff k ((q : PowerSeries ℚ) * f) = (q : ℚ) * coeff k f := by
  rw [← map_natCast (C (R := ℚ)) q, coeff_C_mul]

theorem main' : ∀ n : ℕ, 3 ≤ n →
    ((n : ℚ) + 1) * a n + 4 * ((n : ℚ) - 1) * a (n - 1) + (-(8 * (n : ℚ))) * a (n - 2)
      + 32 * (-(n : ℚ) + 2) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl,
    show m + 3 - 3 = m from rfl, a_eq, a_eq, a_eq, a_eq]
  have h := U_ode
  have e : (1 + 4 * X) * (1 - 8 * X ^ 2) * d⁄dX ℚ U - (4 + 8 * X) * U =
      d⁄dX ℚ U + ((4 : ℕ) : PowerSeries ℚ) * (X ^ 1 * d⁄dX ℚ U)
        - ((8 : ℕ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ U)
        - ((32 : ℕ) : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ U)
        - ((4 : ℕ) : PowerSeries ℚ) * U - ((8 : ℕ) : PowerSeries ℚ) * (X ^ 1 * U) := by
    push_cast
    ring
  have h0 : coeff (m + 3) ((1 + 4 * X) * (1 - 8 * X ^ 2) * d⁄dX ℚ U - (4 + 8 * X) * U) = 0 := by
    rw [h, sub_self, map_zero]
  rw [e] at h0
  simp only [map_sub, map_add, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative] at h0
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)] at h0
  rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl,
    show m + 3 - 3 = m from rfl] at h0
  push_cast at h0 ⊢
  linear_combination h0

end OMA.P_oeis_a098660_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a098660_c2.main := OMA.P_oeis_a098660_c2.main'
