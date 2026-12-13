import OMAStatements.S_mo_448894
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.prod CategoryTheory.Prod

theorem OMA.solution : type_of% @OMA.S_mo_448894.main := by
  intro J K C _ _ _ _ _ _ _ F
  refine ⟨⟨colimitLimitToLimitColimit F, fun j k => ι_colimitLimitToLimitColimit_π F j k, ?_⟩,
    ⟨colimitCurrySwapCompColimIsoColimitCurryCompColim F, fun j k =>
      colimitCurrySwapCompColimIsoColimitCurryCompColim_ι_ι_hom F⟩⟩
  intro g hg
  apply colimit.hom_ext
  intro k
  apply limit.hom_ext
  intro j
  rw [Category.assoc, hg j k, Category.assoc, ι_colimitLimitToLimitColimit_π]
