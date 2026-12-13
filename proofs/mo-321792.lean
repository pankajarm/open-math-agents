import OMAStatements.S_mo_321792
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_321792.main := by
  intro R _ _
  refine ⟨IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R),
    IsFractionRing.ringEquivOfRingEquivHom_injective R (FractionRing R), fun σ => ⟨fun r => ?_, ?_⟩⟩
  · exact IsFractionRing.ringEquivOfRingEquiv_algebraMap σ r
  · intro τ hτ
    have h : τ.toRingHom =
        (IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R) σ).toRingHom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors R)
      ext r
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.coe_toRingHom, hτ, IsFractionRing.ringEquivOfRingEquivHom_apply,
        IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    ext x
    exact RingHom.congr_fun h x
