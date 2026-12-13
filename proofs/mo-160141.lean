import OMAStatements.S_mo_160141
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_160141.main := by
  intro R L _ _ _
  refine ⟨fun c => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y z; simp [OMA.S_mo_160141.rescaledBracket, add_lie, smul_add]
  · intro x y z; simp [OMA.S_mo_160141.rescaledBracket, lie_add, smul_add]
  · intro r x y; simp [OMA.S_mo_160141.rescaledBracket, smul_lie, smul_comm c r]
  · intro r x y; simp [OMA.S_mo_160141.rescaledBracket, lie_smul, smul_comm c r]
  · intro x; simp [OMA.S_mo_160141.rescaledBracket]
  · intro x y z
    simp only [OMA.S_mo_160141.rescaledBracket, lie_smul, ← smul_add]
    rw [show ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 from ?_]
    · simp
    · have := lie_jacobi x y z
      exact this
  · intro u
    refine ⟨LinearEquiv.smulOfUnit u⁻¹, fun x y => ?_⟩
    show (u⁻¹ : Rˣ) • ⁅x, y⁆ = (u : R) • ⁅(u⁻¹ : Rˣ) • x, (u⁻¹ : Rˣ) • y⁆
    simp only [Units.smul_def, smul_lie, lie_smul, smul_smul]
    congr 1
    rw [← mul_assoc, Units.mul_inv, one_mul]
