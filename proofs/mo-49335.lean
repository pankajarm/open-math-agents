import OMAStatements.S_mo_49335
import Mathlib
-- Credit: @pankajarm

open UniformSpace

namespace OMA.X200w1H

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def extL (f : V →ₗᵢ[ℝ] V) : Completion V →ₗᵢ[ℝ] Completion V where
  toLinearMap := (f.toContinuousLinearMap.completion).toLinearMap
  norm_map' := by
    have hi : Isometry (Completion.map f) := f.isometry.completion_map
    have : Isometry (f.toContinuousLinearMap.completion) := hi
    exact (AddMonoidHomClass.isometry_iff_norm _).1 this

theorem extL_coe (f : V →ₗᵢ[ℝ] V) (v : V) : extL f (v : Completion V) = ((f v : V) : Completion V) :=
  ContinuousLinearMap.completion_apply_coe _ v

theorem cext {f g : Completion V → Completion V} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v : V, f v = g v) : f = g :=
  Completion.ext hf hg h

noncomputable def extE (f : V ≃ₗᵢ[ℝ] V) : Completion V ≃ₗᵢ[ℝ] Completion V where
  toFun := extL f.toLinearIsometry
  invFun := extL f.symm.toLinearIsometry
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    have := cext (f := fun x => extL f.symm.toLinearIsometry (extL f.toLinearIsometry x))
      (g := id) ((extL _).continuous.comp (extL _).continuous) continuous_id (fun v => by
        simp only [extL_coe, id]
        simp)
    exact congrFun this x
  right_inv x := by
    have := cext (f := fun x => extL f.toLinearIsometry (extL f.symm.toLinearIsometry x))
      (g := id) ((extL _).continuous.comp (extL _).continuous) continuous_id (fun v => by
        simp only [extL_coe, id]
        simp)
    exact congrFun this x
  norm_map' := (extL f.toLinearIsometry).norm_map

theorem extE_coe (f : V ≃ₗᵢ[ℝ] V) (v : V) : extE f (v : Completion V) = ((f v : V) : Completion V) :=
  extL_coe _ v

theorem eqE {e₁ e₂ : Completion V ≃ₗᵢ[ℝ] Completion V}
    (h : ∀ v : V, e₁ (v : Completion V) = e₂ v) : e₁ = e₂ := by
  apply LinearIsometryEquiv.ext
  intro x
  exact congrFun (cext e₁.continuous e₂.continuous h) x

theorem sol : type_of% @OMA.S_mo_49335.main := by
  intro G V _ _ _ ρ
  let ρHat : G →* (Completion V ≃ₗᵢ[ℝ] Completion V) :=
    { toFun := fun g => extE (ρ g)
      map_one' := by
        apply eqE
        intro v
        rw [extE_coe, map_one]
        rfl
      map_mul' := by
        intro g h
        apply eqE
        intro v
        rw [extE_coe, map_mul]
        show _ = extE (ρ g) (extE (ρ h) (v : Completion V))
        rw [extE_coe, extE_coe]
        rfl }
  refine ⟨ρHat, fun g v => extE_coe (ρ g) v, ?_⟩
  intro ρ' hρ'
  ext1 g
  apply eqE
  intro v
  rw [hρ']
  exact (extE_coe (ρ g) v).symm

end OMA.X200w1H

theorem OMA.solution : type_of% @OMA.S_mo_49335.main := OMA.X200w1H.sol
