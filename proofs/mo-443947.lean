import OMAStatements.S_mo_443947
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_443947.main := by
  intro I J _ _ f F
  refine ⟨⟨?_⟩, fun j => ⟨Functor.isPointwiseRightKanExtensionRanCounit f.op F j⟩⟩
  let adj := f.op.ranAdjunction (Type _)
  let T : CostructuredArrow (OMA.S_mo_443947.fstar f) F :=
    CostructuredArrow.mk (adj.counit.app F)
  have hT : ∀ X : CostructuredArrow (OMA.S_mo_443947.fstar f) F,
      (OMA.S_mo_443947.fstar f).map (adj.homEquiv X.left F X.hom) ≫ adj.counit.app F = X.hom := by
    intro X
    have h := adj.homEquiv_counit (g := adj.homEquiv X.left F X.hom)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  let toT : ∀ X : CostructuredArrow (OMA.S_mo_443947.fstar f) F, X ⟶ T := fun X =>
    CostructuredArrow.homMk (adj.homEquiv X.left F X.hom) (hT X)
  have hTT : adj.homEquiv T.left F T.hom = 𝟙 _ := by
    show adj.homEquiv _ F (adj.counit.app F) = 𝟙 _
    rw [← Equiv.eq_symm_apply, adj.homEquiv_counit]
    simp
  exact
    { desc := fun s => s.ι.app T
      fac := fun s X => by
        have := s.ι.naturality (toT X)
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at this
        exact this
      uniq := fun s m hm => by
        have := hm T
        change adj.homEquiv T.left F T.hom ≫ m = _ at this
        rw [hTT] at this
        exact (Category.id_comp m).symm.trans this }
