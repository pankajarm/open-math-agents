import OMAStatements.S_mo_393347
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

/-- The functor from the one-object category on `End d` to `C`. -/
def OMA.x202w6Fun (C : Type) [SmallCategory C] [Unique C] :
    SingleObj (End (default : C)) ⥤ C where
  obj _ := default
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance OMA.x202w6Full (C : Type) [SmallCategory C] [Unique C] : (OMA.x202w6Fun C).Full where
  map_surjective f := ⟨f, rfl⟩

instance OMA.x202w6Faithful (C : Type) [SmallCategory C] [Unique C] :
    (OMA.x202w6Fun C).Faithful where
  map_injective h := h

instance OMA.x202w6Ess (C : Type) [SmallCategory C] [Unique C] :
    (OMA.x202w6Fun C).EssSurj where
  mem_essImage _ := ⟨SingleObj.star _, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_393347.main := by
  refine ⟨fun M _ => ⟨SingleObj.toEnd M⟩, fun C _ _ => ?_⟩
  have : (OMA.x202w6Fun C).IsEquivalence := { }
  exact ⟨(OMA.x202w6Fun C).asEquivalence⟩
