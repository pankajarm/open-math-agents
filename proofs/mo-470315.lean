import OMAStatements.S_mo_470315
import Mathlib
-- Credit: @pankajarm

noncomputable def OMA.x203w8Act {G k M : Type} [Group G] [CommRing k] [AddCommGroup M]
    [DistribMulAction G M] : G →* (AddMonoidAlgebra k M ≃ₐ[k] AddMonoidAlgebra k M) where
  toFun g := AddMonoidAlgebra.domCongr k k (DistribMulAction.toAddEquiv M g)
  map_one' := by
    apply AlgEquiv.ext
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single m r => simp [AddMonoidAlgebra.domCongr_single]
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single m r => simp [AddMonoidAlgebra.domCongr_single, mul_smul]

theorem OMA.solution : type_of% @OMA.S_mo_470315.main := by
  intro G k M _ _ _ _
  exact ⟨OMA.x203w8Act, fun g m r => by
    simp [OMA.x203w8Act, AddMonoidAlgebra.domCongr_single]⟩
