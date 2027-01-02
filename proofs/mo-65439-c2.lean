import OMAStatements.S_mo_65439_c2
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Group.Subgroup.Basic

open OMA.S_mo_65439_c2

private lemma pullComp {K U V W : Type} [Field K] [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module K U] [Module K V] [Module K W] (q : ℕ)
    (e : U ≃ₗ[K] V) (d : V ≃ₗ[K] W) :
    pull q (e.trans d) = (pull q e).comp (pull q d) := by
  unfold pull
  rw [← exteriorPower.map_comp, LinearMap.dualMap_comp_dualMap]
  rfl

private lemma pullId {K V : Type} [Field K] [AddCommGroup V] [Module K V] (q : ℕ) :
    pull q (LinearEquiv.refl K V) = LinearMap.id := by
  unfold pull
  rw [LinearEquiv.refl_toLinearMap, LinearMap.dualMap_id, exteriorPower.map_id]

private noncomputable def dualAction {K C V : Type} [Field K] [Group C] [AddCommGroup V]
    [Module K V] (q : ℕ) (r : C →* (V ≃ₗ[K] V)) :
    C →* Module.End K (Forms K q V) where
  toFun g := pull q (r g⁻¹)
  map_one' := by
    rw [inv_one, map_one]
    exact pullId q
  map_mul' := by
    intro g h
    rw [mul_inv_rev, map_mul, LinearEquiv.mul_eq_trans, pullComp]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_65439_c2.main := by
  intro K G C Γ T V _ _ _ _ _ _ _ _ π ρ m τ e hs hk he q
  let r : C →* (V ≃ₗ[K] V) := π.liftOfSurjective hs ⟨ρ, hk⟩
  have hr (g : G) : r (π g) = ρ g := by
    simp [r, MonoidHom.liftOfSurjective]
  have hσ (g : G) : dualAction q r (π g) = pull q (ρ g⁻¹) := by
    change pull q (r (π g)⁻¹) = _
    rw [← map_inv, hr]
  refine ⟨dualAction q r, hσ, ?_, ?_⟩
  · have inv {U W : Type} [AddCommGroup U] [AddCommGroup W] [Module K U] [Module K W]
        (d : U ≃ₗ[K] W) (w : Forms K q W) : pull q d.symm (pull q d w) = w := by
      rw [← LinearMap.comp_apply, ← pullComp, LinearEquiv.symm_trans_self, pullId]
      rfl
    exact ⟨Function.LeftInverse.injective (inv e),
      Function.RightInverse.surjective (show Function.RightInverse (pull q e.symm) (pull q e) from inv e.symm)⟩
  · intro γ w
    have hc : e.trans (ρ (m γ)⁻¹) = (τ γ⁻¹).trans e := by
      rw [← map_inv]
      exact LinearEquiv.ext fun t => (he γ⁻¹ t).symm
    rw [hσ, ← LinearMap.comp_apply, ← pullComp, hc, pullComp, LinearMap.comp_apply]
