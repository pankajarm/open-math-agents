import OMAStatements.S_mo_157055
import Mathlib

namespace OMA.P157055

open OMA.S_mo_157055

theorem dim1 (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ringKrullDim R = ((1 : ℕ) : WithBot ℕ∞) := by
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one R]; rfl

theorem gcm (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsNoetherianRing R] : GeneralizedCohenMacaulay R (ModuleCat.of R R) := by
  intro i hi
  have h2 : Module.supportDim R (ModuleCat.of R R) = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [← dim1 R]; exact Module.supportDim_self_eq_ringKrullDim R
  rw [h2] at hi
  match i, hi with
  | 0, _ => infer_instance
  | n + 1, hi => exfalso; norm_cast at hi

theorem mgcm (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsNoetherianRing R] : MaximalGeneralizedCohenMacaulay R (ModuleCat.of R R) :=
  ⟨Module.supportDim_self_eq_ringKrullDim R, gcm R⟩

end OMA.P157055

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157055.main) := by
  intro h
  have key := h (PowerSeries (ULift ℚ)) 1 (OMA.P157055.dim1 _) (OMA.P157055.gcm _)
    (ModuleCat.of _ (PowerSeries (ULift ℚ)))
    (OMA.P157055.mgcm _)
    (ModuleCat.of _ (LinearMap.ker (LinearMap.id : PowerSeries (ULift ℚ) →ₗ[PowerSeries (ULift ℚ)]
      PowerSeries (ULift ℚ))))
    ⟨ModuleCat.of _ (PowerSeries (ULift ℚ)), Module.Free.self _, Module.Finite.self _,
      LinearMap.id, Function.surjective_id, by simp, ⟨LinearEquiv.refl _ _⟩⟩
  have h1 := key.1
  have hs : Subsingleton (LinearMap.ker (LinearMap.id : PowerSeries (ULift ℚ) →ₗ[PowerSeries (ULift ℚ)]
      PowerSeries (ULift ℚ))) := ⟨fun a b => Subtype.ext (by
        have ha := a.2
        have hb := b.2
        simp only [LinearMap.mem_ker, LinearMap.id_apply] at ha hb
        rw [ha, hb])⟩
  rw [Module.supportDim_eq_bot_of_subsingleton] at h1
  rw [OMA.P157055.dim1] at h1
  exact absurd h1 (by simp)
