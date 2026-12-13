import OMAStatements.S_mo_432534
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

namespace OMA.X201w4C

lemma obj_ext {C : Type} [SmallCategory C] {d : C} (A B : Over d) (e : A.left = B.left)
    (hh : A.hom = eqToHom e ≫ B.hom) : A = B := by
  obtain ⟨Al, ⟨⟨⟩⟩, Ah⟩ := A
  obtain ⟨Bl, ⟨⟨⟩⟩, Bh⟩ := B
  change Al = Bl at e
  subst e
  simp only [eqToHom_refl, Category.id_comp] at hh
  subst hh
  rfl

theorem sol : type_of% @OMA.S_mo_432534.main := by
  intro C _ c d
  constructor
  · intro f g hfg
    have h1 := congrArg (fun H : {H : Over c ⥤ Over d // H ⋙ Over.forget d = Over.forget c} =>
      H.1.obj (Over.mk (𝟙 c))) hfg
    have h2 := congr_arg_heq Comma.hom h1
    have h3 : 𝟙 c ≫ f = 𝟙 c ≫ g := eq_of_heq h2
    simpa using h3
  · rintro ⟨H, h⟩
    have eo : ∀ X : Over c, (H.obj X).left = X.left := fun X =>
      congrArg (fun F : Over c ⥤ C => F.obj X) h
    let one : Over c := Over.mk (𝟙 c)
    let f : c ⟶ d := eqToHom (eo one).symm ≫ (H.obj one).hom
    have ehom : ∀ X : Over c, (H.obj X).hom = eqToHom (eo X) ≫ X.hom ≫ f := by
      intro X
      let m : X ⟶ one := Over.homMk X.hom (by simp [one])
      have w := Over.w (H.map m)
      have hc := Functor.congr_hom h m
      have hl : (H.map m).left = eqToHom (eo X) ≫ X.hom ≫ eqToHom (eo one).symm := by
        simpa [m] using hc
      rw [← w, hl]
      simp [f]
    have eobj : ∀ X : Over c, (Over.map f).obj X = H.obj X := by
      intro X
      symm
      exact obj_ext _ _ (eo X) (by rw [ehom X]; simp)
    refine ⟨f, ?_⟩
    apply Subtype.ext
    refine CategoryTheory.Functor.ext eobj ?_
    intro X Y g
    ext
    have hc := Functor.congr_hom h g
    simp at hc
    simp [hc]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans, eqToHom_refl,
      Category.comp_id]

end OMA.X201w4C

theorem OMA.solution : type_of% @OMA.S_mo_432534.main := OMA.X201w4C.sol
