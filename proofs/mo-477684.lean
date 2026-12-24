import OMAStatements.S_mo_477684
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_477684.main := by
  intro a b
  unfold OMA.S_mo_477684.fibreEuler
  constructor
  · rw [if_pos]
    intro z _
    exact ⟨Submodule.mem_top, Submodule.mem_top⟩
  · have h : (∀ z ∈ (⊤ : Submodule ℂ ℂ), a*z ∈ (⊥ : Submodule ℂ ℂ) ∧ b*z ∈ (⊥ : Submodule ℂ ℂ)) ↔ (a = 0 ∧ b = 0) := by
      constructor
      · intro h
        have h1 := h 1 Submodule.mem_top
        rw [Submodule.mem_bot, Submodule.mem_bot, mul_one, mul_one] at h1
        exact h1
      · rintro ⟨rfl, rfl⟩ z _
        simp
    by_cases hab : a = 0 ∧ b = 0
    · rw [if_pos (h.2 hab), if_pos hab]
    · rw [if_neg (fun k => hab (h.1 k)), if_neg hab]
