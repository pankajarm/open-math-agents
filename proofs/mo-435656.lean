import OMAStatements.S_mo_435656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  refine ⟨?_, ?_⟩
  · intro G _ ⟨c, hc⟩
    have h1 : c = 1 := by rw [← hc 1 1]; simp
    rw [eq_bot_iff, commutator_eq_closure]
    rw [Subgroup.closure_le]
    rintro g ⟨a, b, rfl⟩
    rw [hc, h1]
    exact Subgroup.one_mem _
  · simp
