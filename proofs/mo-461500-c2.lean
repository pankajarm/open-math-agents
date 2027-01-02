import OMAStatements.S_mo_461500_c2
import Mathlib

namespace MO461500C2

open CategoryTheory

/-- The functor from the one-object groupoid of `End x` to `C`, sending the point to `x`. -/
def incl {C : Type} [Groupoid.{0} C] (x : C) : SingleObj (End x) ⥤ C :=
  SingleObj.functor (MonoidHom.id (End x))

lemma incl_map {C : Type} [Groupoid.{0} C] (x : C) {a b : SingleObj (End x)} (f : a ⟶ b) :
    (incl x).map f = f := rfl

instance incl_faithful {C : Type} [Groupoid.{0} C] (x : C) : (incl x).Faithful where
  map_injective := by
    intro a b f g h
    rw [incl_map, incl_map] at h
    exact h

instance incl_full {C : Type} [Groupoid.{0} C] (x : C) : (incl x).Full where
  map_surjective := by
    intro a b f
    exact ⟨f, rfl⟩

lemma incl_essSurj {C : Type} [Groupoid.{0} C] (x : C) (h : ∀ y : C, Nonempty (x ≅ y)) :
    (incl x).EssSurj where
  mem_essImage y := ⟨SingleObj.star _, ⟨(h y).some⟩⟩

end MO461500C2

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_461500_c2.main := by
  intro C _ x h
  refine ⟨?_, fun y => ⟨((h y).some).conj⟩⟩
  have := MO461500C2.incl_essSurj x h
  have : (MO461500C2.incl x).IsEquivalence := {}
  exact ⟨(MO461500C2.incl x).asEquivalence.symm⟩
