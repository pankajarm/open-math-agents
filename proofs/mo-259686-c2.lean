import OMAStatements.S_mo_259686_c2
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_259686_c2

open CategoryTheory
open CategoryTheory.Sigma

private theorem same {I : Type} {Y : I → Type} [∀ i, Groupoid.{0} (Y i)]
    {u v : Σ i, Y i} (f : u ⟶ v) : u.1 = v.1 := by
  change SigmaHom u v at f
  cases f
  rfl

private theorem liftThrough {X A B : Type} [Category.{0} X] [Category.{0} A] [Category.{0} B]
    (F : X ⥤ B) (U : A ⥤ B) [U.Full] [U.Faithful]
    (h : ∀ x, ∃ y, U.obj y = F.obj x) :
    ∃ L : X ⥤ A, Nonempty (L ⋙ U ≅ F) := by
  let g := fun x => Classical.choose (h x)
  have hg : ∀ x, U.obj (g x) = F.obj x := fun x => Classical.choose_spec (h x)
  let L : X ⥤ A := {
    obj := g
    map := fun {x y} f => U.preimage (eqToHom (hg x) ≫ F.map f ≫ eqToHom (hg y).symm)
    map_id := by
      intro x
      apply U.map_injective
      simp
    map_comp := by
      intro x y z f g'
      apply U.map_injective
      simp }
  refine ⟨L, ⟨NatIso.ofComponents (fun x => eqToIso (hg x)) ?_⟩⟩
  intro x y f
  simp [L]

theorem OMA.solution : type_of% @OMA.S_mo_259686_c2.main := by
  intro X _
  constructor
  · constructor
    · rintro ⟨⟨x⟩,hx⟩ I c hc
      refine ⟨c x, ?_, fun i hi => (hi x).symm⟩
      intro y
      obtain ⟨f⟩ := hx y x
      exact hc y x f
    · intro h
      constructor
      · by_contra hX
        obtain ⟨x,_⟩ := h X id (fun x y _ => (hX ⟨x⟩).elim)
        exact hX ⟨x⟩
      · intro x y
        let c := fun z => Nonempty (x ⟶ z)
        have hc : ∀ z w : X, (z ⟶ w) → c z = c w := by
          intro z w f
          apply propext
          exact ⟨fun ⟨g⟩ => ⟨g ≫ f⟩, fun ⟨g⟩ => ⟨g ≫ Groupoid.inv f⟩⟩
        obtain ⟨_,hp,_⟩ := h Prop c hc
        exact Eq.mp ((hp x).trans (hp y).symm) (show c x from ⟨𝟙 x⟩)
  · rintro ⟨⟨x⟩,hx⟩ I Y _
    refine ⟨?_, ?_, ?_⟩
    · intro F
      let i := (F.obj x).1
      let U : Y i ⥤ Σ j, Y j := incl i
      have h : ∀ y, ∃ z, U.obj z = F.obj y := by
        intro y
        obtain ⟨f⟩ := hx y x
        have e : (F.obj y).1 = i := same (F.map f)
        generalize F.obj y = o at e ⊢
        rcases o with ⟨j,z⟩
        change j = i at e
        subst j
        exact ⟨z,rfl⟩
      refine ⟨i, liftThrough F U h, ?_⟩
      rintro j ⟨L,⟨e⟩⟩
      exact same (e.hom.app x)
    · intro i j L M e
      exact same (e.app x)
    · intro i L M e
      exact ⟨Functor.fullyFaithfulCancelRight (incl i : Y i ⥤ Σ j, Y j) e⟩
