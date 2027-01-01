import OMAStatements.S_mo_446862_c2
import Mathlib.Init

open OMA.S_mo_446862_c2

private theorem equality (x y : Bool) :
    plus x = minus y ↔ x = false ∧ y = false := by
  cases x <;> cases y <;> decide

private theorem polarForm (x y : Bool) :
    polar plus x y = (if x && y then 2 else 0) := by
  cases x <;> cases y <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_446862_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> decide
  · intro x y z
    cases x <;> cases y <;> cases z <;> decide
  · intro x y
    rw [polarForm, polarForm, Bool.and_comm]
  · intro x
    constructor
    · intro h
      have e := h true
      cases x
      · rfl
      · exact False.elim ((by decide : polar plus true true ≠ 0) e)
    · rintro rfl y
      rw [polarForm]
      rfl
  · exact ⟨true, true, by decide, rfl⟩
  · exact ⟨true, true, by decide, rfl⟩
  · rintro ⟨x, y, ne, h⟩
    obtain ⟨rfl, rfl⟩ := (equality x y).1 h
    exact ne rfl
  · intro x y
    cases x <;> cases y <;> decide
