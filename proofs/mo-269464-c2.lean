import OMAStatements.S_mo_269464_c2
import Mathlib.CategoryTheory.Iso

open OMA.S_mo_269464_c2

open CategoryTheory

private theorem recover {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) (R : D ⥤ C) (A : DualStep F R)
    (hf : ∀ a b : C, Function.Bijective (F.map (X := a) (Y := b))) (x : C) :
    Nonempty (R.obj (F.obj x) ≅ x) := by
  let z := R.obj (F.obj x)
  let h := fun t : C => fun f : t ⟶ x => A.hom t (F.obj x) (F.map f)
  have bij (t : C) : Function.Bijective (h t) :=
    (A.hom t (F.obj x)).bijective.comp (hf t x)
  have natural (t s : C) (g : t ⟶ s) (f : s ⟶ x) : h t (g ≫ f) = g ≫ h s f := by
    unfold h
    rw [F.map_comp, A.natural]
  let i : x ⟶ z := h x (𝟙 x)
  obtain ⟨p, hp⟩ := (bij z).2 (𝟙 z)
  have hi : i ≫ p = 𝟙 x := by
    apply (bij x).1
    rw [natural, hp, Category.comp_id]
  have hp' : p ≫ i = 𝟙 z := by
    change p ≫ h x (𝟙 x) = 𝟙 z
    rw [← natural, Category.comp_id, hp]
  exact ⟨⟨p,i,hp',hi⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_269464_c2.main := by
  intro X P M _ _ _ pull push tensor dual image exceptional A B C F R hf hs
  let D : DualStep F R :=
    { hom := fun x y => (C.hom _ _).trans ((B.hom _ _).trans (A.hom _ _))
      natural := by
        intro x z y u v
        change A.hom _ _ (B.hom _ _ (C.hom _ _ (image.map (tensor.map (pull.map u)) ≫ v))) =
          u ≫ A.hom _ _ (B.hom _ _ (C.hom _ _ v))
        rw [C.natural, B.natural, A.natural] }
  refine ⟨recover F R D hf, ?_⟩
  intro y
  obtain ⟨x, ⟨e⟩⟩ := hs y
  obtain ⟨p⟩ := recover F R D hf x
  exact ⟨F.mapIso ((R.mapIso e).symm ≪≫ p) ≪≫ e⟩
