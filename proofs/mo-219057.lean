import OMAStatements.S_mo_219057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219057.main := by
  intro n rows x
  induction rows with
  | nil => simp [OMA.S_mo_219057.scan]
  | cons row rows ih =>
    by_cases h : OMA.S_mo_219057.inHalfspace x row
    · simp only [OMA.S_mo_219057.scan, if_pos h, List.mem_cons, List.length_cons]
      refine ⟨?_, by omega⟩
      rw [ih.1]
      constructor
      · rintro hr r (rfl | hm)
        · exact h
        · exact hr r hm
      · intro hr r hm
        exact hr r (Or.inr hm)
    · simp only [OMA.S_mo_219057.scan, if_neg h, List.mem_cons, List.length_cons]
      refine ⟨?_, by omega⟩
      simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨row, Or.inl rfl, h⟩
