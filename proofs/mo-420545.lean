import OMAStatements.S_mo_420545
import Mathlib

-- Credit: @pankajarm

theorem OMA.heyting_lem_aux (H : Type) [HeytingAlgebra H]
    (hem : ∀ a : H, a ⊔ aᶜ = ⊤) (a b : H) :
    a ⊓ aᶜ = ⊥ ∧ aᶜᶜ = a ∧ a ⇨ b = aᶜ ⊔ b := by
  refine ⟨inf_compl_self a, ?_, ?_⟩
  · apply le_antisymm
    · calc aᶜᶜ = aᶜᶜ ⊓ (a ⊔ aᶜ) := by rw [hem, inf_top_eq]
        _ = (aᶜᶜ ⊓ a) ⊔ (aᶜᶜ ⊓ aᶜ) := inf_sup_left _ _ _
        _ ≤ a := by
          apply sup_le inf_le_right
          rw [inf_comm, inf_compl_self]; exact bot_le
    · exact le_compl_compl
  · apply le_antisymm
    · calc a ⇨ b = (a ⇨ b) ⊓ (a ⊔ aᶜ) := by rw [hem, inf_top_eq]
        _ = ((a ⇨ b) ⊓ a) ⊔ ((a ⇨ b) ⊓ aᶜ) := inf_sup_left _ _ _
        _ ≤ aᶜ ⊔ b := by
          apply sup_le
          · rw [inf_comm, inf_himp]; exact le_sup_of_le_right inf_le_right
          · exact le_sup_of_le_left inf_le_right
    · exact sup_le (compl_le_himp) le_himp
  
theorem OMA.solution : type_of% @OMA.S_mo_420545.main :=
  fun H _ hem a b => OMA.heyting_lem_aux H hem a b
