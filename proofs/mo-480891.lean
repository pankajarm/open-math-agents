import OMAStatements.S_mo_480891
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.x387w3_fwd (C : Type) [SmallCategory C] (X : C)
    (h : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op X)))
    (J : Type) [SmallCategory J] [IsFiltered J] (D : J ⥤ C) [HasColimit D] :
    IsIso (colimit.post D (coyoneda.obj (op X))) := by
  have := h.preserves_filtered_colimits J
  infer_instance

theorem OMA.x387w3_bwd (C : Type) [SmallCategory C] (X : C)
    (h : ∀ (J : Type) [SmallCategory J] [IsFiltered J] (D : J ⥤ C) [HasColimit D],
          IsIso (colimit.post D (coyoneda.obj (op X)))) :
    PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op X)) := by
  constructor
  intro J _ _
  constructor
  intro D
  by_cases hD : HasColimit D
  · have := h J D
    exact preservesColimit_of_isIso_post (F := D) (G := coyoneda.obj (op X))
  · constructor
    intro c hc
    exact absurd (HasColimit.mk ⟨c, hc⟩) hD

theorem OMA.solution : type_of% @OMA.S_mo_480891.main := by
  intro C _ X
  exact ⟨fun h J _ _ D _ => OMA.x387w3_fwd C X h J D, fun h => OMA.x387w3_bwd C X h⟩
