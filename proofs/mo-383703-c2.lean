import OMAStatements.S_mo_383703_c2
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap

open Polynomial OMA.S_mo_383703_c2

theorem OMA.solution : type_of% @OMA.S_mo_383703_c2.main := by
  intro R _ A B _ _ _ _ n x y f hx hy hxy
  subst y
  have surj : Function.Surjective f := by
    intro b
    obtain ⟨P, rfl⟩ := hy.1 b
    exact ⟨aeval x P, (aeval_algHom_apply f x P).symm⟩
  have top (Q : R[X]) :
      x ^ (n + 1) * aeval x Q = 0 ↔ Q.coeff 0 = 0 := by
    rw [← aeval_X_pow (R := R), ← map_mul, hx.2]
    constructor
    · intro h
      have hc := X_pow_dvd_iff.mp h (n + 1) (Nat.lt_succ_self _)
      simpa [coeff_X_pow_mul'] using hc
    · intro h
      obtain ⟨S, hS⟩ := X_dvd_iff.mpr h
      rw [hS, ← mul_assoc, ← pow_succ]
      exact dvd_mul_right _ _
  have inj : Function.Injective (fun r : R => x ^ (n + 1) * algebraMap R A r) := by
    intro r s hrs
    have h : x ^ (n + 1) * aeval x (C (r - s)) = 0 := by
      rw [aeval_C, map_sub, mul_sub, sub_eq_zero]
      exact hrs
    simpa [sub_eq_zero] using (top _).mp h
  have ker (a : A) : f a = 0 ↔ ∃ r : R, x ^ (n + 1) * algebraMap R A r = a := by
    obtain ⟨P, rfl⟩ := hx.1 a
    rw [← aeval_algHom_apply, hy.2]
    constructor
    · rintro ⟨Q, rfl⟩
      refine ⟨Q.coeff 0, ?_⟩
      rw [map_mul, aeval_X_pow, ← aeval_C, ← sub_eq_zero, ← mul_sub, ← map_sub, top]
      simp
    · rintro ⟨r, hr⟩
      have he : aeval x (P - X ^ (n + 1) * C r) = 0 := by
        rw [map_sub, map_mul, aeval_X_pow, aeval_C, hr, sub_self]
      have hd := (hx.2 _).mp he
      exact (dvd_sub_left (dvd_mul_right _ _)).mp
        ((pow_dvd_pow X (Nat.le_succ _)).trans hd)
  refine ⟨surj, inj, ker, ?_⟩
  intro k hk a b
  rw [← map_sub]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := surj z
    have h : f ((a - b) - x ^ k * c) = 0 := by
      rw [map_sub, map_mul, map_pow, hz, sub_self]
    obtain ⟨r, hr⟩ := (ker _).mp h
    apply (dvd_sub_left (dvd_mul_right _ c)).mp
    rw [← hr]
    exact dvd_mul_of_dvd_left (pow_dvd_pow x hk) _
  · intro h
    simpa only [map_pow] using map_dvd f h
