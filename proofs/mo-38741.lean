import OMAStatements.S_mo_38741
import Mathlib

namespace OMA.W3011.mo38741

open Polynomial OMA.S_mo_38741

theorem partA (R : Type) [CommRing R] [IsDomain R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0) (a b : (FractionRing R)ˣ) :
    cartierEquation R (b / a) = cartierEquation R (jacobian M hM) ↔
      b / (a * jacobian M hM) ∈ regularUnits R := by
  unfold cartierEquation
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  have : (b / a)⁻¹ * jacobian M hM = (b / (a * jacobian M hM))⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ac_rfl
  rw [this, inv_mem_iff]

theorem partB (R : Type) [CommRing R] [IsDomain R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0)
    (P Q : (Matrix (Fin n) (Fin n) R)ˣ) :
    ∃ h' : (P.val * M * Q.val).det ≠ 0,
      cartierEquation R (jacobian (P.val * M * Q.val) h') =
        cartierEquation R (jacobian M hM) := by
  set dP : Rˣ := Units.map (Matrix.detMonoidHom) P
  set dQ : Rˣ := Units.map (Matrix.detMonoidHom) Q
  have hdP : (dP : R) = P.val.det := rfl
  have hdQ : (dQ : R) = Q.val.det := rfl
  have hne : (P.val * M * Q.val).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, ← hdP, ← hdQ]
    exact mul_ne_zero (mul_ne_zero dP.ne_zero hM) dQ.ne_zero
  refine ⟨hne, ?_⟩
  unfold cartierEquation
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  have key : jacobian (P.val * M * Q.val) hne =
      jacobian M hM * Units.map (algebraMap R (FractionRing R)).toMonoidHom (dP * dQ) := by
    apply Units.ext
    simp only [jacobian, Units.val_mk0, Units.val_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [hdP, hdQ]
    simp only [map_mul, Matrix.det_mul]
    ring
  rw [key, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  exact inv_mem ⟨dP * dQ, rfl⟩

theorem partC :
    cartierEquation ℚ[X] (affineLineCoordinate / 1) ≠
      cartierEquation ℚ[X]
        (jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp)) := by
  unfold cartierEquation
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, Ne, QuotientGroup.eq]
  have hj : jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp) = 1 := by
    apply Units.ext
    simp [jacobian]
  rw [hj, div_one, mul_one, inv_mem_iff]
  rintro ⟨u, hu⟩
  have h1 : algebraMap ℚ[X] (FractionRing ℚ[X]) (u : ℚ[X]) =
      algebraMap ℚ[X] (FractionRing ℚ[X]) X := by
    have := congrArg Units.val hu
    simpa [affineLineCoordinate] using this
  have h2 : (u : ℚ[X]) = X := IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]) h1
  exact Polynomial.not_isUnit_X (h2 ▸ u.isUnit)

end OMA.W3011.mo38741

theorem OMA.solution : type_of% @OMA.S_mo_38741.main :=
  ⟨OMA.W3011.mo38741.partA, OMA.W3011.mo38741.partB, OMA.W3011.mo38741.partC⟩
