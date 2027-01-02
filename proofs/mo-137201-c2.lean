import OMAStatements.S_mo_137201_c2
open CategoryTheory OMA.S_mo_137201_c2

namespace Zigzags
noncomputable section
variable {C : Type} [SmallCategory C] (μ : Selection C)
variable {D : Type} [Groupoid D] (F : C ⥤ D)

private def edges : Vertex μ ⥤q D where
  obj x := F.obj x.pt
  map {x y} e := Sum.elim (fun f => F.map f) (fun h => inv (F.map h.val))
    (show (x.pt ⟶ y.pt) ⊕ {f : y.pt ⟶ x.pt // μ f} from e)

private lemma go {x y : C} (f : x ⟶ y) :
    (Paths.lift (edges μ F)).map (arrow μ f) = F.map f :=
  Paths.lift_toPath (edges μ F) (Sum.inl f : (⟨x⟩ : Vertex μ) ⟶ (⟨y⟩ : Vertex μ))

private lemma ret {x y : C} (f : x ⟶ y) (h : μ f) :
    (Paths.lift (edges μ F)).map (back μ f h) = inv (F.map f) :=
  Paths.lift_toPath (edges μ F) (Sum.inr ⟨f,h⟩ : (⟨y⟩ : Vertex μ) ⟶ (⟨x⟩ : Vertex μ))

private def extend : Enhanced μ ⥤ D :=
  CategoryTheory.Quotient.lift (Rules μ) (Paths.lift (edges μ F)) (by
    intro _ _ f g h
    cases h with
    | ident x => erw [go,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]; rfl
    | mul f g => erw [go,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp, go, go]; rfl
    | fgf f h => erw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,go,ret,IsIso.inv_hom_id,Category.comp_id]
    | gfg f h => erw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,go,ret,IsIso.hom_inv_id,Category.comp_id])

private lemma extendsFun : inclusion μ ⋙ extend μ F = F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact go μ F f

private lemma forced (H : Enhanced μ ⥤ D) {x y : C} (f : x ⟶ y) (h : μ f) :
    inv ((inclusion μ ⋙ H).map f) =
      H.map ((Quotient.functor (Rules μ)).map (back μ f h)) := by
  apply IsIso.inv_eq_of_inv_hom_id
  apply (cancel_epi ((inclusion μ ⋙ H).map f)).mp
  rw [Category.comp_id]
  have he := CategoryTheory.Quotient.sound (Rules μ) (Rules.fgf f h)
  have he' := congrArg (fun u => H.map u) he
  simp only [CategoryTheory.Functor.map_comp] at he'
  exact he'

private lemma recovers (H : Enhanced μ ⥤ D) : extend μ (inclusion μ ⋙ H) = H := by
  apply Quotient.lift_unique'
  refine Paths.ext_functor rfl ?_
  intro x y e
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  change (x ⟶ y) ⊕ {f : y ⟶ x // μ f} at e
  rcases e with f | ⟨f,h⟩
  · exact go μ (inclusion μ ⋙ H) f
  · exact (ret μ (inclusion μ ⋙ H) f h).trans (forced μ H f h)

private lemma test {X : Type} [SmallCategory X] (H : FreeGroupoid X ⥤ FreeGroupoid X)
    (h : FreeGroupoid.of X ⋙ H = FreeGroupoid.of X) : H = 𝟭 _ :=
  (FreeGroupoid.lift_unique _ _ h).trans (FreeGroupoid.lift_unique (FreeGroupoid.of X) (𝟭 (FreeGroupoid X)) (CategoryTheory.Functor.comp_id _)).symm

private lemma cancel (H G : Enhanced μ ⥤ D) (h : inclusion μ ⋙ H = inclusion μ ⋙ G) :
    H = G :=
  (recovers μ H).symm.trans ((congrArg (extend μ) h).trans (recovers μ G))

end
end Zigzags

open Zigzags

theorem OMA.solution : type_of% @OMA.S_mo_137201_c2.main := by
  intro C _ μ
  refine ⟨FreeGroupoid.lift (extend μ (FreeGroupoid.of C)),test _ ?_,test _ ?_⟩
  · rw [← CategoryTheory.Functor.assoc, FreeGroupoid.of_comp_map,
      CategoryTheory.Functor.assoc, FreeGroupoid.lift_spec, extendsFun]
  · rw [← CategoryTheory.Functor.assoc,FreeGroupoid.lift_spec]
    apply cancel
    rw [← CategoryTheory.Functor.assoc,extendsFun,FreeGroupoid.of_comp_map]
