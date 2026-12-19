import OMAStatements.S_mo_290917
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_290917.main := by
  intro A B C _ _ _ f g h η
  constructor
  · intro hK k
    constructor
    · intro β₁ β₂ hβ
      exact Functor.hom_ext_of_isLeftKanExtension h η β₁ β₂ hβ
    · intro γ
      exact ⟨h.descOfIsLeftKanExtension η k γ, h.descOfIsLeftKanExtension_fac η k γ⟩
  · intro hb
    refine ⟨⟨Limits.IsInitial.ofUniqueHom
      (fun Y => StructuredArrow.homMk ((hb Y.right).2 Y.hom).choose ?_) ?_⟩⟩
    · exact ((hb Y.right).2 Y.hom).choose_spec
    · intro Y m
      apply StructuredArrow.ext
      apply (hb Y.right).1
      have h1 := StructuredArrow.w m
      simp only [Functor.LeftExtension.mk, StructuredArrow.mk_hom_eq_self,
        Functor.whiskeringLeft_obj_map] at h1
      have h2 := ((hb Y.right).2 Y.hom).choose_spec
      exact h1.trans h2.symm
