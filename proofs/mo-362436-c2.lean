import OMAStatements.S_mo_362436_c2
import Mathlib.CategoryTheory.Opposites

open CategoryTheory OMA.S_mo_362436_c2

theorem OMA.solution : type_of% @OMA.S_mo_362436_c2.main := by
  intro C D E _ _ _ F G H J a b
  refine ⟨?_,?_,rfl,rfl,rfl,rfl⟩
  · let e (x : Dᵒᵖ) (y : Cᵒᵖ) : (G.op.obj x ⟶ y) ≃ (x ⟶ F.op.obj y) :=
      { toFun := fun f => ((a.hom y.unop x.unop).symm f.unop).op
        invFun := fun f => (a.hom y.unop x.unop f.unop).op
        left_inv := by intro f; simp
        right_inv := by intro f; simp }
    refine ⟨⟨e, ?_, ?_⟩, fun _ _ _ => rfl⟩
    · intro x x' y f g
      have he : (a.hom y.unop x.unop).symm (g.unop ≫ G.map f.unop) =
          (a.hom y.unop x'.unop).symm g.unop ≫ f.unop := by
        apply (a.hom _ _).injective
        rw [Equiv.apply_symm_apply, a.post, Equiv.apply_symm_apply]
      exact congrArg Quiver.Hom.op he
    · intro x y y' f g
      have he : (a.hom y'.unop x.unop).symm (g.unop ≫ f.unop) =
          F.map g.unop ≫ (a.hom y.unop x.unop).symm f.unop := by
        apply (a.hom _ _).injective
        rw [Equiv.apply_symm_apply, a.pre, Equiv.apply_symm_apply]
      exact congrArg Quiver.Hom.op he
  · refine ⟨⟨fun x z => (b.hom (F.obj x) z).trans (a.hom x (J.obj z)), ?_, ?_⟩,
        fun _ _ _ => rfl⟩
    · intro x x' z f g
      change a.hom _ _ (b.hom _ _ (H.map (F.map f) ≫ g)) = _
      rw [b.pre, a.pre]
      rfl
    · intro x z z' f g
      change a.hom _ _ (b.hom _ _ (f ≫ g)) = _
      rw [b.post,a.post]
      rfl
