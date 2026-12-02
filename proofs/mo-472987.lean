import OMAStatements.S_mo_472987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472987.main := by
  refine ⟨continuous_top (t := ⊥), ?_, ?_⟩
  · intro Y f _
    exact ⟨f, ⟨continuous_top (t := ⊤), rfl⟩, fun g hg => hg.2⟩
  · intro h0
    have h : (⊤ : TopologicalSpace Bool) = ⊥ := (@induced_id Bool ⊤).symm.trans h0
    have h1 : @IsOpen Bool ⊥ ({true} : Set Bool) := @isOpen_discrete Bool ⊥ ⟨rfl⟩ _
    rw [← h, TopologicalSpace.isOpen_top_iff] at h1
    rcases h1 with h1 | h1
    · simp at h1
    · have := h1 ▸ Set.mem_univ false
      simp at this
