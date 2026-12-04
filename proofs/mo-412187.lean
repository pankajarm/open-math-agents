import OMAStatements.S_mo_412187
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_412187.main := by
  intro C _ _ _ A B Z
  refine ⟨fun f g => ?_, fun f g => ?_⟩
  · exact ⟨Iso.refl _, Category.id_comp _ |>.trans (Category.comp_id _).symm,
      Category.id_comp _ |>.trans (Category.comp_id _).symm⟩
  · refine ⟨pushoutIsoUnopPullback f g, ?_, ?_⟩
    · exact (pushoutIsoUnopPullback_inl_hom f g).trans (congrArg Quiver.Hom.unop (Category.comp_id _).symm)
    · exact (pushoutIsoUnopPullback_inr_hom f g).trans (congrArg Quiver.Hom.unop (Category.comp_id _).symm)
