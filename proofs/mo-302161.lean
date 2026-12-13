import OMAStatements.S_mo_302161
import Mathlib
-- Credit: @pankajarm

open Polynomial

theorem x198d_part1 (K : Type) [Field K] [CharZero K] (t : K) (ht : t ≠ 0) :
    ∃ a b c : Polynomial (Polynomial K),
        a * (X ^ 2 - C (X ^ 3) - C (C t)) +
        b * (-(3 : Polynomial (Polynomial K)) * C (X ^ 2)) +
        c * ((2 : Polynomial (Polynomial K)) * X) = 1 := by
  refine ⟨-C (C t⁻¹), C X * C (C (3 * t)⁻¹), X * C (C (2 * t)⁻¹), ?_⟩
  have h1 : C (C t⁻¹) * C (C t) = (1 : Polynomial (Polynomial K)) := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ ht]; simp
  have h3 : (3 : Polynomial (Polynomial K)) * C (C (3 * t)⁻¹) = C (C t⁻¹) := by
    rw [show (3 : Polynomial (Polynomial K)) = C (C 3) by rw [map_ofNat C, map_ofNat C], ← map_mul, ← map_mul]
    congr 2; field_simp
  have h2 : (2 : Polynomial (Polynomial K)) * C (C (2 * t)⁻¹) = C (C t⁻¹) := by
    rw [show (2 : Polynomial (Polynomial K)) = C (C 2) by rw [map_ofNat C, map_ofNat C], ← map_mul, ← map_mul]
    congr 2; field_simp
  simp only [map_pow]
  linear_combination h1 - (C X) ^ 3 * h3 + X ^ 2 * h2

theorem x198d_part2 : ¬ IsIntegrallyClosed OMA.S_mo_302161.CuspRing := by
  intro hic
  set R := OMA.S_mo_302161.CuspRing
  have m2 : (X ^ 2 : ℂ[X]) ∈ R := by
    show (X ^ 2 : ℂ[X]).coeff 1 = 0
    simp [coeff_X_pow]
  have m3 : (X ^ 3 : ℂ[X]) ∈ R := by
    show (X ^ 3 : ℂ[X]).coeff 1 = 0
    simp [coeff_X_pow]
  let x2 : R := ⟨X ^ 2, m2⟩
  let x3 : R := ⟨X ^ 3, m3⟩
  let F := FractionRing R
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hx2 : algebraMap R F x2 ≠ 0 := by
    intro h
    have : x2 = 0 := hinj (by rw [h, map_zero])
    have := congrArg Subtype.val this
    simp [x2] at this
  have key : x3 * x3 = x2 * (x2 * x2) := by
    apply Subtype.ext
    simp only [x2, x3, Subring.coe_mul]
    ring
  set z := algebraMap R F x3 / algebraMap R F x2
  have hz : IsIntegral R z := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C x2, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      rw [sub_eq_zero, div_pow]
      rw [div_eq_iff (pow_ne_zero 2 hx2)]
      rw [pow_two, ← map_mul, key, pow_two, map_mul, map_mul]
  obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := F)).1 hz
  have h' : r * x2 = x3 := by
    apply hinj
    rw [map_mul, hr, div_mul_cancel₀ _ hx2]
  have h'' := congrArg Subtype.val h'
  simp only [Subring.coe_mul, x2, x3] at h''
  have hrX : (r : ℂ[X]) = X := by
    have hX : (X ^ 2 : ℂ[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
    apply mul_right_cancel₀ hX
    rw [h'']; ring
  have := r.2
  change (r : ℂ[X]).coeff 1 = 0 at this
  rw [hrX, coeff_X_one] at this
  exact one_ne_zero this

theorem OMA.solution : type_of% @OMA.S_mo_302161.main :=
  ⟨x198d_part1, x198d_part2⟩
