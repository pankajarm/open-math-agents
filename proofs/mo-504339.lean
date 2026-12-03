import OMAStatements.S_mo_504339
import Mathlib

open CategoryTheory CategoryTheory.Functor in
theorem OMA.solution : type_of% @OMA.S_mo_504339.main := by
  intro C _
  refine ⟨NatIso.ofComponents (fun F => NatIso.ofComponents
    (fun X => Equiv.toIso (Equiv.ulift.trans yonedaEquiv.symm)) ?_) ?_⟩
  · intro X Y f
    ext a
    change yonedaEquiv.symm (F.map f a.down) = yoneda.map f.unop ≫ yonedaEquiv.symm a.down
    exact yonedaEquiv_symm_map f a.down
  · intro F G α
    ext X a
    change yonedaEquiv.symm (α.app X a.down) = yonedaEquiv.symm a.down ≫ α
    exact (yonedaEquiv_symm_naturality_right _ α a.down).symm
