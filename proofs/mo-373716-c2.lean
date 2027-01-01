import OMAStatements.S_mo_373716_c2
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

open CategoryTheory OMA.S_mo_373716_c2

theorem OMA.solution : type_of% @OMA.S_mo_373716_c2.main := by
  intro C D _ _ _ _ L R _ _ adj
  have := adj.right_adjoint_additive
  refine ⟨Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj, ?_⟩
  intro T X Y Z f g fg
  refine ⟨by rw [← R.map_comp, fg, R.map_zero], ?_⟩
  have closed (a : L.obj T ⟶ Y) :
      a ≫ g = 0 ↔ adj.homEquiv T Y a ≫ R.map g = 0 := by
    rw [← adj.homEquiv_naturality_right]
    conv => rhs; rhs; rw [← adj.homAddEquiv_zero T Z]
    exact (adj.homEquiv T Z).injective.eq_iff.symm
  let e : cycles (L.obj T) g ≃ cycles T (R.map g) :=
    Equiv.subtypeEquiv (adj.homEquiv T Y) closed
  have respects (a b : cycles (L.obj T) g) :
      rel (L.obj T) f g a b ↔ rel T (R.map f) (R.map g) (e a) (e b) := by
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨adj.homEquiv T X w, ?_⟩
      rw [← adj.homEquiv_naturality_right, hw, adj.homAddEquiv_sub]
      rfl
    · rintro ⟨w,hw⟩
      refine ⟨(adj.homEquiv T X).symm w, ?_⟩
      apply (adj.homEquiv T Y).injective
      rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, adj.homAddEquiv_sub]
      exact hw
  exact ⟨Quot.congr e respects, fun a => ⟨e a, rfl, rfl⟩⟩
