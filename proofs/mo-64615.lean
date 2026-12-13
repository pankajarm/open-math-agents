import OMAStatements.S_mo_64615
import Mathlib
-- Credit: @pankajarm

/-- Precomposition by a continuous automorphism, as an automorphism of the character group. -/
noncomputable def OMA.dualAutX203 {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    (α : K ≃* K) (hα : Continuous α) (hαs : Continuous α.symm) :
    MulAut (ContinuousMonoidHom K Circle) where
  toFun χ := χ.comp ⟨α.toMonoidHom, hα⟩
  invFun χ := χ.comp ⟨α.symm.toMonoidHom, hαs⟩
  left_inv χ := by
    ext k
    exact congrArg (fun z => ((χ z : Circle) : ℂ)) (α.apply_symm_apply k)
  right_inv χ := by
    ext k
    exact congrArg (fun z => ((χ z : Circle) : ℂ)) (α.symm_apply_apply k)
  map_mul' χ ψ := by
    ext k
    rfl

theorem OMA.dualAutX203_apply {K : Type} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] (α : K ≃* K) (hα : Continuous α) (hαs : Continuous α.symm)
    (χ : ContinuousMonoidHom K Circle) (k : K) :
    OMA.dualAutX203 α hα hαs χ k = χ (α k) := rfl

theorem OMA.dualAutX203_symm_apply {K : Type} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] (α : K ≃* K) (hα : Continuous α) (hαs : Continuous α.symm)
    (χ : ContinuousMonoidHom K Circle) (k : K) :
    (OMA.dualAutX203 α hα hαs).symm χ k = χ (α.symm k) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_64615.main := by
  intro K _ _ _ α β F hα hαs hβ hβs hF hFs
  refine ⟨OMA.dualAutX203 α hα hαs, OMA.dualAutX203 β hβ hβs, OMA.dualAutX203 F hF hFs,
    fun χ k => rfl, fun χ k => rfl, fun χ k => rfl, ?_⟩
  intro hconj χ
  ext k
  rw [OMA.dualAutX203_symm_apply, OMA.dualAutX203_apply, OMA.dualAutX203_apply,
    OMA.dualAutX203_apply, hconj]
