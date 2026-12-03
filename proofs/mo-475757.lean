import OMAStatements.S_mo_475757
import Mathlib

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_475757.main := by
  intro C _ _ _ D _ _ _ F _ X Y
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left]
  unfold OMA.S_mo_475757.homComparison OMA.S_mo_475757.dualToHom
    OMA.S_mo_475757.dualComparison
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  have h1 : ∀ {A B : C} (g : X ⊗ A ⟶ B), F.obj X ◁ F.map (MonoidalClosed.curry g) ≫
      Functor.LaxMonoidal.μ F X _ ≫ F.map ((ihom.ev X).app B) =
      Functor.LaxMonoidal.μ F X A ≫ F.map g := by
    intro A B g
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry]
  rw [h1]
  simp only [Functor.map_comp, Functor.LaxMonoidal.associativity_inv_assoc,
    Functor.LaxMonoidal.left_unitality]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc,
    associator_inv_naturality_middle_assoc]
  congr 1
  simp only [← comp_whiskerRight_assoc]
  congr 2
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality_assoc, Functor.Monoidal.η_ε, Category.comp_id,
    ← MonoidalClosed.uncurry_eq]
  unfold OMA.S_mo_475757.homComparison
  rw [MonoidalClosed.uncurry_curry]
