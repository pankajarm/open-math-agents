import OMAStatements.S_mo_339031
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_339031

theorem OMA.solution : type_of% @OMA.S_mo_339031.main := by
  intro G _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [conjOp]
  · intro x
    refine ⟨fun a b h => ?_, fun y => ⟨x⁻¹ * y * x, ?_⟩⟩
    · simp only [conjOp] at h; simpa using h
    · simp [conjOp, mul_assoc]
  · intro x y z; simp [conjOp, mul_assoc]
  · refine ⟨fun p q h => ?_, fun q => ⟨(q.2, q.2⁻¹ * q.1 * q.2), ?_⟩⟩
    · simp only [braidMap, conjOp, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      refine Prod.ext h2 ?_
      rw [h2] at h1
      simpa using h1
    · simp [braidMap, conjOp, mul_assoc]
  · intro t; simp [sigma1, sigma2, braidMap, conjOp, mul_assoc]
