import OMAStatements.S_mo_422214
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_422214.main := by
  have h1 : Scheme.Spec.{0}.IsRightAdjoint := ΓSpec.adjunction.isRightAdjoint
  have h2 : PreservesLimitsOfSize.{0, 0} Scheme.Spec.{0} :=
    ΓSpec.adjunction.rightAdjoint_preservesLimits
  refine ⟨⟨h1, h2⟩, ?_, ?_, ?_⟩
  · intro I _ R s hs
    exact ⟨isLimitOfPreserves Scheme.Spec hs.op⟩
  · intro I _ D _
    let E : I ⥤ CommRingCat.{0}ᵒᵖ := D ⋙ Scheme.Γ.rightOp
    let e : E ⋙ Scheme.Spec ≅ D :=
      NatIso.ofComponents (fun i => (D.obj i).isoSpec.symm) (fun {i j} f => by
        exact (Scheme.isoSpec_inv_naturality (D.map f)))
    have hl : IsLimit ((Cones.postcompose e.hom).obj (Scheme.Spec.mapCone (limit.cone E))) :=
      (IsLimit.postcomposeHomEquiv e _).symm (isLimitOfPreserves Scheme.Spec (limit.isLimit E))
    refine ⟨⟨⟨_, hl⟩⟩, fun c hc => ?_⟩
    have i := hc.conePointUniqueUpToIso hl
    have : IsAffine ((Cones.postcompose e.hom).obj (Scheme.Spec.mapCone (limit.cone E))).pt := by
      change IsAffine (Scheme.Spec.obj _)
      infer_instance
    exact IsAffine.of_isIso i.hom
  · intro I _ _ D _ _ _ c hc
    refine ⟨fun i => ?_, ?_⟩
    · exact isAffineHom_π_app D c hc i
    · exact nonempty_isColimit_Γ_mapCocone D c hc
