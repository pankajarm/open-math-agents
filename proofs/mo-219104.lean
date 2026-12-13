import OMAStatements.S_mo_219104
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_219104.main := by
  intro G k V W _ _ _ _ _ _ _ _ ρ σ
  refine ⟨fun g h => ?_, fun g => ?_, fun g => ?_⟩
  · unfold OMA.S_mo_219104.repChar
    rw [map_mul, map_mul]
    have : ((ρ h * ρ g * ρ h⁻¹ : V ≃ₗ[k] V) : V →ₗ[k] V)
        = (ρ h : V →ₗ[k] V) ∘ₗ ((ρ g : V →ₗ[k] V) ∘ₗ (ρ h⁻¹ : V →ₗ[k] V)) := by
      ext; rfl
    rw [this, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    have h2 : (ρ h⁻¹ : V →ₗ[k] V) ∘ₗ (ρ h : V →ₗ[k] V) = LinearMap.id := by
      ext v
      show (ρ h⁻¹ * ρ h) v = v
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [h2, LinearMap.comp_id]
  · unfold OMA.S_mo_219104.repChar
    exact LinearMap.trace_prodMap' _ _
  · unfold OMA.S_mo_219104.repChar
    exact LinearMap.trace_tensorProduct' _ _
