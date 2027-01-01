import OMAStatements.S_mo_26339_c2
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open PowerSeries OMA.S_mo_26339_c2

theorem OMA.solution : type_of% @OMA.S_mo_26339_c2.main := by
  intro K _ t ht hn m
  have chart (u : K) : fixedTerm m u =
      PowerSeries.mk (fun r => u ^ (m + 2*r) / (1 - (u⁻¹)^2)) := by
    symm
    unfold fixedTerm
    have h : constantCoeff (1 - C (u^2) * X) ≠ 0 := by simp
    apply (PowerSeries.eq_mul_inv_iff_mul_eq h).mpr
    rw [mul_sub, mul_one, ← mul_assoc]
    apply PowerSeries.ext
    intro r
    cases r with
    | zero =>
      rw [map_sub, coeff_zero_mul_X, sub_zero, coeff_zero_C, coeff_mk]
      simp
    | succ r =>
      rw [map_sub, coeff_succ_mul_X, coeff_mul_C, coeff_C_of_ne_zero r.succ_ne_zero,
          coeff_mk, coeff_mk, sub_eq_zero]
      rw [show m + 2 * (r + 1) = m + 2*r + 2 by omega, pow_add u (m+2*r)]
      ring
  have fixed (n : ℕ) : t ^ n / (1 - (t⁻¹)^2) +
      (t⁻¹) ^ n / (1 - t^2) = symChar n t := by
    have h₁ : 1 - (t⁻¹)^2 = t⁻¹ * (t - t⁻¹) := by
      rw [mul_sub,inv_mul_cancel₀ ht,sq]
    have h₂ : 1 - t^2 = -t * (t - t⁻¹) := by
      rw [neg_mul,mul_sub,mul_inv_cancel₀ ht,sq]
      ring
    have geo := (Commute.all t t⁻¹).geom_sum₂ hn (n+1)
    rw [h₁,h₂]
    unfold symChar
    rw [show n + 1 - 1 = n by omega] at geo
    rw [geo,pow_succ,pow_succ]
    have dne := sub_ne_zero.mpr hn
    field_simp
    <;> ring
  apply PowerSeries.ext
  intro r
  rw [map_add, chart, chart, coeff_mk, coeff_mk, coeff_mk, inv_inv]
  exact fixed _
