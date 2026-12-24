import OMAStatements.S_mo_20824
import Mathlib

namespace OMA_H_S
open OMA.S_mo_20824

theorem iff_ (R : Type) [CommRing R] (α β : R) : IsWt2Invariant α β ↔ (β = 4 * α ∧ 12 * α = 0) := by
  constructor
  · intro h
    have h1 := h ⟨0,0,0,0,0⟩ ⟨1,1,0,0⟩
    have h2 := h ⟨0,0,0,0,0⟩ ⟨1,0,1,0⟩
    simp [wt2, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂] at h1 h2
    have e : β = 4 * α := by linear_combination -h2
    refine ⟨e, ?_⟩
    linear_combination h1 - 3 * e
  · rintro ⟨e, h⟩ W C
    simp only [wt2, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂]
    subst e
    linear_combination ((C.u⁻¹ : Rˣ) : R)^2 * C.r * h
end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_20824.main := by
  refine ⟨OMA_H_S.iff_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro α β h
    obtain ⟨e, h'⟩ := (OMA_H_S.iff_ ℤ α β).1 h
    omega
  · rw [OMA_H_S.iff_]
    exact ⟨by decide, by decide⟩
  · intro W
    simp [OMA.S_mo_20824.wt2, WeierstrassCurve.b₂]
  · refine ⟨⟨0,1,0,0,1⟩, ⟨?_⟩, ?_⟩
    · rw [isUnit_iff_ne_zero]
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      decide
    · simp [WeierstrassCurve.b₂]
      decide
