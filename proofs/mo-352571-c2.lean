import OMAStatements.S_mo_352571_c2
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Logic.Small.Basic

open CategoryTheory CategoryTheory.Limits OMA.S_mo_352571_c2

theorem OMA.solution : type_of% @OMA.S_mo_352571_c2.main := by
  intro C _ _ I X Y f large weak distinct
  have obstruction (T : Type) (key : I → T)
      (detect : ∀ i j, key i = key j →
        ∀ (W : C) (g : W ⟶ X), g ≫ f i = 0 → g ≫ f j = 0) : False := by
    have factor (i j : I) (e : key i = key j) : ∃ u : Y i ⟶ Y j, f i ≫ u = f j := by
      obtain ⟨W, g, hg, w⟩ := weak i
      exact w _ (f j) (detect i j e W g hg)
    have hinj : Function.Injective key := by
      intro i j e
      exact distinct i j (factor i j e) (factor j i e.symm)
    exact large (small_of_injective hinj)
  constructor
  · intro F hF
    let key := fun i (x y : F.obj X) => F.map (f i) x = F.map (f i) y
    apply obstruction _ key
    intro i j e W g hg
    have hz : (0 : W ⟶ X) ≫ f j = 0 := zero_comp
    apply F.map_injective
    rw [← hz, F.map_comp, F.map_comp]
    apply ConcreteCategory.hom_ext
    intro x
    change key j (F.map g x) (F.map (0 : W ⟶ X) x)
    rw [← e]
    have h : F.map g ≫ F.map (f i) = F.map (0 : W ⟶ X) ≫ F.map (f i) := by
      rw [← F.map_comp, ← F.map_comp, hg, zero_comp]
    exact ConcreteCategory.congr_hom h x
  · intro A D sep
    let key := fun i (a : A) (p : D a ⟶ X) => p ≫ f i = 0
    apply obstruction _ key
    intro i j e W g hg
    apply sep W (Y j)
    intro a p
    rw [comp_zero, ← Category.assoc]
    change key j a (p ≫ g)
    rw [← e]
    change (p ≫ g) ≫ f i = 0
    rw [Category.assoc, hg, comp_zero]
