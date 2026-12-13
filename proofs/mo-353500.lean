import OMAStatements.S_mo_353500
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_353500 in
theorem OMA.solution : type_of% @OMA.S_mo_353500.main := by
  intro G H _ _ τ α hequiv hpeif
  refine ⟨fun x y => ?_, fun x y => ?_, fun g₁ g₂ => ?_, fun g => ⟨?_, ?_⟩, fun a b c => ?_,
    fun a => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun a₁ a₂ b₁ b₂ h1 h2 => ?_⟩
  · simp [src]
  · simp only [tgt, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, hequiv]
    group
  · ext <;> simp [idMor]
  · simp [src, idMor]
  · simp [tgt, idMor]
  · ext <;> simp [vcomp, mul_assoc]
  · ext <;> simp [vcomp, idMor, tgt]
  · ext <;> simp [vcomp, idMor, src]
  · simp [src, vinv, tgt]
  · simp [src, vinv, tgt]
  · ext <;> simp [vcomp, vinv, idMor, src]
  · ext <;> simp [vcomp, vinv, idMor, tgt]
  · simp only [src, tgt] at h1 h2
    have key : α a₂.right b₂.left * a₁.left = a₁.left * α a₁.right b₂.left := by
      rw [h1, map_mul, MulAut.mul_apply, hpeif]
      group
    ext
    · simp only [vcomp, SemidirectProduct.mul_left, map_mul]
      calc a₂.left * α a₂.right b₂.left * (a₁.left * α a₁.right b₁.left)
          = a₂.left * (α a₂.right b₂.left * a₁.left) * α a₁.right b₁.left := by group
        _ = a₂.left * (a₁.left * α a₁.right b₂.left) * α a₁.right b₁.left := by rw [key]
        _ = _ := by group
    · simp [vcomp]
