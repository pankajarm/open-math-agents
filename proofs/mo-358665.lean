import OMAStatements.S_mo_358665
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.aux_358665 {C D : Type} [SmallCategory C] [SmallCategory D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) (h1 : G.Full) (h2 : G.Faithful) (h3 : F.ReflectsIsomorphisms) :
    F.IsEquivalence := by
  have hc : ∀ Y, IsIso (adj.counit.app Y) := fun Y => inferInstance
  have hu : ∀ X, IsIso (adj.unit.app X) := by
    intro X
    have e := adj.left_triangle_components X
    have : IsIso (F.map (adj.unit.app X)) := by
      have h : F.map (adj.unit.app X) = inv (adj.counit.app (F.obj X)) := by
        rw [← cancel_mono (adj.counit.app (F.obj X))]
        simp
      rw [h]; infer_instance
    exact isIso_of_reflects_iso _ F
  exact adj.toEquivalence.isEquivalence_functor

theorem OMA.solution : type_of% @OMA.S_mo_358665.main := by
  intro C D _ _ F G adj h1 h2 h3
  exact OMA.aux_358665 adj h1 h2 h3
