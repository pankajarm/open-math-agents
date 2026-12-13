import OMAStatements.S_mo_394972
import Mathlib
-- Credit: @pankajarm

open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_394972.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    exact ⟨id, fun X hX => by rw [Set.image_id]; exact hX⟩
  · rintro A B C ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨G ∘ F, fun X hX => by rw [Set.image_comp]; exact hG _ (hF X hX)⟩
  · rintro A B ⟨F, hF⟩ hA
    unfold OMA.S_mo_394972.minCard
    apply le_csInf (hA.image _)
    rintro c ⟨X, hX, rfl⟩
    calc sInf ((fun X : Set (ℕ → ℕ) => #X) '' B) ≤ #(F '' X) :=
          csInf_le' ⟨F '' X, hF X hX, rfl⟩
      _ ≤ #X := Cardinal.mk_image_le
