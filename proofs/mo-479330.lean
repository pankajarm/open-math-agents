import OMAStatements.S_mo_479330
import Mathlib
-- Credit: @pankajarm
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_479330.main := by
  intro C _ D _ F G adj₁ adj₂ h
  have he : adj₁ = adj₂ := by
    apply Adjunction.ext
    exact h
  exact ⟨he ▸ rfl, he⟩
