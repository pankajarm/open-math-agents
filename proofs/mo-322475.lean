import OMAStatements.S_mo_322475
import Mathlib
-- Credit: @pankajarm

namespace OMA.X322475

open OMA.S_mo_322475

lemma jac_expand {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    (b : L →ₗ[R] L →ₗ[R] L) (x y z : L) :
    deformedBracket b x (deformedBracket b y z) +
      deformedBracket b y (deformedBracket b z x) +
      deformedBracket b z (deformedBracket b x y) =
    (⁅x, b y z⁆ + b x ⁅y, z⁆ + b x (b y z)) +
      (⁅y, b z x⁆ + b y ⁅z, x⁆ + b y (b z x)) +
      (⁅z, b x y⁆ + b z ⁅x, y⁆ + b z (b x y)) := by
  have hj := lie_jacobi x y z
  have e : deformedBracket b x (deformedBracket b y z) +
      deformedBracket b y (deformedBracket b z x) +
      deformedBracket b z (deformedBracket b x y) =
    (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) +
    ((⁅x, b y z⁆ + b x ⁅y, z⁆ + b x (b y z)) +
      (⁅y, b z x⁆ + b y ⁅z, x⁆ + b y (b z x)) +
      (⁅z, b x y⁆ + b z ⁅x, y⁆ + b z (b x y))) := by
    simp only [deformedBracket, lie_add, map_add]
    abel
  rw [e, hj, zero_add]

theorem sol : type_of% @OMA.S_mo_322475.main := by
  intro R L _ _ _ b
  have halt : ∀ x : L, deformedBracket b x x = b x x := by
    intro x; simp [deformedBracket]
  simp only [halt, jac_expand]

end OMA.X322475

theorem OMA.solution : type_of% @OMA.S_mo_322475.main := OMA.X322475.sol
