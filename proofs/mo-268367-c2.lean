import OMAStatements.S_mo_268367_c2
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Yoneda

open OMA.S_mo_268367_c2

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_268367_c2.main := by
  intro C _ T H e
  refine ⟨fun c => ⟨(e.app c).symm⟩, ?_⟩
  intro X Y f
  let E (Z : H.Algebra) (c : C) : (test H c ⟶ Z) ≃ Z.A.obj (op c) :=
    (H.adj.homEquiv (yoneda.obj c) Z).trans yonedaEquiv
  have nat (g : X ⟶ Y) (c : C) (t : test H c ⟶ X) :
      E Y c (t ≫ g) = g.f.app (op c) (E X c t) := by
    exact (congrArg (fun q : yoneda.obj c ⟶ H.forget.obj Y => yonedaEquiv q)
      (H.adj.homEquiv_naturality_right t g)).trans
        (yonedaEquiv_comp (H.adj.homEquiv (yoneda.obj c) X t) (H.forget.map g))
  have sur (c : C) :
      Function.Surjective (fun t : test H c ⟶ X => t ≫ f) ↔
      Function.Surjective (f.f.app (op c)) := by
    constructor
    · intro h y
      obtain ⟨u,rfl⟩ := (E Y c).surjective y
      obtain ⟨t,rfl⟩ := h u
      exact ⟨E X c t, (nat f c t).symm⟩
    · intro h u
      obtain ⟨x,hx⟩ := h (E Y c u)
      obtain ⟨t,rfl⟩ := (E X c).surjective x
      exact ⟨t, (E Y c).injective ((nat f c t).trans hx)⟩
  refine ⟨?_, ⟨fun h a => (sur a.unop).mp (h _), fun h a => (sur a).mpr (h _)⟩, ?_⟩
  · intro g h
    apply H.forget.map_injective
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨t,rfl⟩ := (E X a.unop).surjective x
    exact (nat f _ t).symm.trans ((congrArg (E Y _) (h _ t)).trans (nat g _ t))
  · constructor
    · intro h
      have app (c : C) : IsIso (f.f.app (op c)) := by
        apply (isIso_iff_bijective _).mpr
        refine ⟨?_, (sur c).mp (h c).2⟩
        intro x y he
        obtain ⟨t,rfl⟩ := (E X c).surjective x
        obtain ⟨u,rfl⟩ := (E X c).surjective y
        have eq : t ≫ f = u ≫ f :=
          (E Y c).injective ((nat f c t).trans (he.trans (nat f c u).symm))
        exact congrArg (E X c) ((h c).1 eq)
      haveI ha : ∀ a, IsIso (f.f.app a) := fun a => app a.unop
      haveI := NatIso.isIso_of_isIso_app f.f
      exact Monad.algebra_iso_of_iso H f
    · intro hi c
      constructor
      · intro t u h
        exact (cancel_mono f).mp h
      · intro t
        refine ⟨t ≫ inv f, ?_⟩
        simp
