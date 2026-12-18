import OMAStatements.S_mo_268533
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_268533 in
theorem OMA.solution : type_of% @OMA.S_mo_268533.main := by
  refine ⟨fun i => by cases i <;> exact ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · refine Prod.ext (funext fun i => by cases i <;> rfl)
      (Prod.ext (funext fun i => by cases i <;> rfl) (funext fun i => by cases i <;> rfl))
  · rintro ⟨f, -, h⟩
    have e := (h.1 Sheet.a).symm.trans (h.2.2 Sheet.a)
    generalize f (p Sheet.a) = y at e
    generalize f Sheet.a = x at e
    cases x <;> cases e
