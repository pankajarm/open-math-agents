import OMAStatements.S_mo_455658
import Mathlib
-- Credit: @pankajarm

open TensorProduct

theorem OMA.tf_inj_aux (R K M N : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.IsTorsionFree R M] (f : M →ₗ[R] N)
    (hf : Function.Injective (LinearMap.baseChange K f)) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  have h1 : (1 : K) ⊗ₜ[R] m = 0 := by
    apply hf
    rw [LinearMap.baseChange_tmul, hm, TensorProduct.tmul_zero, map_zero]
  have hloc : IsLocalizedModule (nonZeroDivisors R) (TensorProduct.mk R K M 1) :=
    inferInstance
  have h2 : (TensorProduct.mk R K M 1) m = 0 := h1
  rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors R)] at h2
  obtain ⟨s, hs⟩ := h2
  exact (smul_eq_zero.mp hs).resolve_left (nonZeroDivisors.ne_zero s.2)

theorem OMA.solution : type_of% @OMA.S_mo_455658.main := by
  intro R K M N _ _ _ _ _ _ _ _ _ _ f hf
  have h := OMA.tf_inj_aux R K M N f hf
  exact ⟨h, LinearMap.ker_eq_bot.mpr h⟩
