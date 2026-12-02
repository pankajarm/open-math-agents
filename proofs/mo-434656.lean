import OMAStatements.S_mo_434656
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have hn' : n ≠ 0 := hn.ne'
  have m1 : (X ^ n + C s : ℂ[X]).Monic := monic_X_pow_add_C s hn'
  have m2 : (X ^ n - C s : ℂ[X]).Monic := monic_X_pow_sub_C s hn'
  have m3 : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]).Monic := monic_X_pow_sub_C _ (by omega)
  apply modByMonic_eq_of_dvd_sub m3
  have d1 : (X ^ n + C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd m1, sub_modByMonic, h1, sub_self]
  have d2 : (X ^ n - C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd m2, sub_modByMonic, h2, sub_self]
  have hc : IsCoprime (X ^ n + C s : ℂ[X]) (X ^ n - C s) := by
    refine ⟨C (1 / (2 * s)), -C (1 / (2 * s)), ?_⟩
    have : C (1 / (2 * s)) * (X ^ n + C s) + -C (1 / (2 * s)) * (X ^ n - C s)
        = C (1 / (2 * s) * (2 * s)) := by
      simp only [map_mul, C_ofNat]; ring
    rw [this, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hs), C_1]
  have := hc.mul_dvd d1 d2
  have e : (X ^ n + C s) * (X ^ n - C s) = (X ^ (2 * n) - C (s ^ 2) : ℂ[X]) := by
    rw [map_pow]; ring
  rwa [e] at this
