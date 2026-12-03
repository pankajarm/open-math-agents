import OMAStatements.S_mo_352712
import Mathlib

namespace OMA.W281

open CategoryTheory CategoryTheory.Limits Opposite

theorem endExt {J : Type*} [Category J] {H : Jᵒᵖ ⥤ J ⥤ Type*} [HasEnd H]
    (z z' : end_ H) (h : ∀ j, end_.π H j z = end_.π H j z') : z = z' := by
  have : (TypeCat.ofHom (fun _ : PUnit => z) : PUnit ⟶ end_ H) =
      TypeCat.ofHom (fun _ : PUnit => z') := by
    apply end_.hom_ext
    intro j
    ext u
    exact h j
  exact congrArg (fun f => (f : PUnit ⟶ end_ H) PUnit.unit) this

theorem endCond {J : Type*} [Category J] {H : Jᵒᵖ ⥤ J ⥤ Type*} [HasEnd H]
    (z : end_ H) {i j : J} (g : i ⟶ j) :
    (H.obj (op i)).map g (end_.π H i z) = (H.map g.op).app j (end_.π H j z) := by
  have := end_.condition H g
  exact congrArg (fun f => f z) this

theorem endExists {J : Type*} [Category J] {H : Jᵒᵖ ⥤ J ⥤ Type*} [HasEnd H]
    (x : ∀ j, (H.obj (op j)).obj j)
    (hx : ∀ ⦃i j : J⦄ (g : i ⟶ j), (H.obj (op i)).map g (x i) = (H.map g.op).app j (x j)) :
    ∃ z : end_ H, ∀ j, end_.π H j z = x j := by
  refine ⟨(end_.lift (X := PUnit) (fun j => TypeCat.ofHom (fun _ => x j)) ?_) PUnit.unit, ?_⟩
  · intro i j g
    ext u
    exact hx g
  · intro j
    have := end_.lift_π (X := PUnit) (fun j => TypeCat.ofHom (fun _ => x j)) (by
      intro i j g; ext u; exact hx g) j
    exact congrArg (fun f => f PUnit.unit) this

end OMA.W281

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Bicategory in
theorem OMA.solution : type_of% @OMA.S_mo_352712.main := by
  intro C _ D _ F G a b
  have hc : ∀ (z : end_ (OMA.S_mo_352712.endDiagram a b)) (i j : WalkingMulticospan
      (OMA.S_mo_352712.incidence C)) (g : i ⟶ j),
      (OMA.S_mo_352712.cells a b).multicospan.map g
        (end_.π (OMA.S_mo_352712.endDiagram a b) i z) =
        end_.π (OMA.S_mo_352712.endDiagram a b) j z := by
    intro z i j g
    have := OMA.W281.endCond z g
    simpa using this
  have hex : ∀ m : StrongTrans.Modification a b, ∃ z : end_ (OMA.S_mo_352712.endDiagram a b),
      ∀ X : C, end_.π (OMA.S_mo_352712.endDiagram a b) (WalkingMulticospan.left X) z =
        ULift.up (m.app X) := by
    intro m
    obtain ⟨z, hz⟩ := OMA.W281.endExists (H := OMA.S_mo_352712.endDiagram a b)
      (fun j => match j with
        | WalkingMulticospan.left X => ULift.up (m.app X)
        | WalkingMulticospan.right f =>
          ULift.up ((a.naturality f.2.2).hom ≫ m.app f.1 ▷ G.map f.2.2)) (by
        intro i j g
        change WalkingMulticospan.Hom i j at g
        cases g with
        | id A => simp
        | fst f => rfl
        | snd f => exact congrArg ULift.up (m.naturality f.2.2))
    exact ⟨z, fun X => hz _⟩
  choose φ hφ using hex
  have hright : ∀ (z : end_ (OMA.S_mo_352712.endDiagram a b)) (f : Σ X Y : C, X ⟶ Y),
      end_.π (OMA.S_mo_352712.endDiagram a b) (WalkingMulticospan.right f) z =
        ULift.up ((a.naturality f.2.2).hom ≫
          (end_.π (OMA.S_mo_352712.endDiagram a b) (WalkingMulticospan.left f.1) z).down ▷
            G.map f.2.2) := by
    intro z f
    exact (hc z _ _ (WalkingMulticospan.Hom.fst f)).symm
  have hext : ∀ z z' : end_ (OMA.S_mo_352712.endDiagram a b),
      (∀ X : C, end_.π (OMA.S_mo_352712.endDiagram a b) (WalkingMulticospan.left X) z =
        end_.π (OMA.S_mo_352712.endDiagram a b) (WalkingMulticospan.left X) z') → z = z' := by
    intro z z' h
    apply OMA.W281.endExt
    intro j
    cases j with
    | left X => exact h X
    | right f => rw [hright z f, hright z' f, h f.1]
  have hinj : Function.Injective φ := by
    intro m m' h
    ext X
    have h1 := hφ m X
    rw [h, hφ m' X] at h1
    exact (congrArg ULift.down h1).symm
  have hsurj : Function.Surjective φ := by
    intro z
    let m : StrongTrans.Modification a b :=
      { app := fun X => (end_.π (OMA.S_mo_352712.endDiagram a b) (WalkingMulticospan.left X) z).down
        naturality := by
          intro X Y f
          have h1 := hc z _ _ (WalkingMulticospan.Hom.fst (J := OMA.S_mo_352712.incidence C)
            ⟨X, Y, f⟩)
          have h2 := hc z _ _ (WalkingMulticospan.Hom.snd (J := OMA.S_mo_352712.incidence C)
            ⟨X, Y, f⟩)
          rw [← h2] at h1
          exact (congrArg ULift.down h1).symm }
    refine ⟨m, hext _ _ fun X => ?_⟩
    rw [hφ m X]
    rfl
  exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, fun m X => hφ m X⟩
