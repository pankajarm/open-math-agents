import OMAStatements.S_mo_269348
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_269348.main := by
  intro p
  constructor
  · intro hp N hN
    have hcop : IsCoprime (p.map (Int.castRingHom ℚ)) ((X ^ N - 1 : ℤ[X]).map (Int.castRingHom ℚ)) := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hN, Polynomial.map_prod]
      apply IsCoprime.prod_right
      intro d hd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      rw [map_cyclotomic]
      refine IsCoprime.symm ?_
      rw [(cyclotomic.irreducible_rat hd0).coprime_iff_not_dvd]
      intro h
      rw [← map_cyclotomic d (Int.castRingHom ℚ)] at h
      exact hp d hd0 ((map_dvd_map (Int.castRingHom ℚ) (Int.cast_injective) (cyclotomic.monic d ℤ)).1 h)
    obtain ⟨a, b, hab⟩ := hcop
    obtain ⟨⟨u, hu⟩, hua⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors ℤ) a
    obtain ⟨⟨v, hv⟩, hvb⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors ℤ) b
    set a' := IsLocalization.integerNormalization (nonZeroDivisors ℤ) a
    set b' := IsLocalization.integerNormalization (nonZeroDivisors ℤ) b
    have hu0 : u ≠ 0 := nonZeroDivisors.ne_zero hu
    have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
    have key : C v * a' * p + C u * b' * (X ^ N - 1) = C (u * v) := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      have e1 : a'.map (Int.castRingHom ℚ) = C (u:ℚ) * a := by
        have t : a'.map (algebraMap ℤ ℚ) = u • a := hua
        rw [algebraMap_int_eq] at t
        rw [t, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]
      have e2 : b'.map (Int.castRingHom ℚ) = C (v:ℚ) * b := by
        have t : b'.map (algebraMap ℤ ℚ) = v • b := hvb
        rw [algebraMap_int_eq] at t
        rw [t, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, e1, e2, eq_intCast, Int.cast_mul, map_mul, Polynomial.map_intCast]
      simp only [map_intCast]
      linear_combination ((u:ℚ[X]) * (v:ℚ[X])) * hab
    refine ⟨u * v, mul_ne_zero hu0 hv0, ?_⟩
    intro G _ s x h1 h2
    have := congrArg (fun q => aeval s q x) key
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, map_one, LinearMap.add_apply,
      Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, h1, h2, sub_self, map_zero,
      add_zero, aeval_C] at this
    rw [mul_comm, mul_smul]
    simpa using this.symm
  · intro h n hn hdvd
    obtain ⟨m, hm, H⟩ := h n hn
    let r := AdjoinRoot.root (cyclotomic n ℤ)
    have hr : aeval r (cyclotomic n ℤ) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hp : aeval r p = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, map_mul, hr, zero_mul]
    have hrn : r ^ n = 1 := by
      have : aeval r (X ^ n - 1 : ℤ[X]) = 0 := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one hn, map_prod]
        exact Finset.prod_eq_zero (Nat.mem_divisors_self n hn.ne') hr
      simpa [sub_eq_zero] using this
    have := H (AdjoinRoot (cyclotomic n ℤ)) (Algebra.lmul ℤ _ r) 1
      (by rw [aeval_algHom_apply, hp, map_zero]; rfl)
      (by rw [← map_pow, hrn]; simp)
    have h3 : AdjoinRoot.mk (cyclotomic n ℤ) (C m) = 0 := by
      rw [AdjoinRoot.mk_C]
      simpa using this
    rw [AdjoinRoot.mk_eq_zero] at h3
    have := Polynomial.eq_zero_of_dvd_of_natDegree_lt h3 (by
      rw [natDegree_C, natDegree_cyclotomic]; exact Nat.totient_pos.2 hn)
    exact hm (C_eq_zero.1 this)
