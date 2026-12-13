import OMAStatements.S_mo_258659
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_258659

theorem OMA.solution : type_of% @OMA.S_mo_258659.main := by
  refine ⟨fun B _ => ⟨?_, ?_, ?_, ?_, ?_⟩, fun G F _ _ φ σ hσ => ⟨?_, ?_⟩⟩
  · intro x y z
    simp only [dualMul, Prod.mk.injEq]
    constructor <;> noncomm_ring
  · intro x
    simp [dualMul]
  · intro x y z
    simp only [dualMul, Prod.mk.injEq]
    constructor <;> noncomm_ring
  · intro x y z
    simp only [dualMul, Prod.mk.injEq]
    constructor <;> noncomm_ring
  · simp [dualMul]
  · intro t a
    rw [MonoidHom.mem_ker]
    simp [cocycle, map_mul, map_inv, hσ]
  · intro t a b
    simp only [cocycle, map_mul, mul_assoc, inv_mul_cancel_left]
