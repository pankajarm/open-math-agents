import OMAStatements.S_mo_315211
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_315211.main := by
  intro C _ a c X β hβ
  refine ⟨fun f => β c (f, 𝟙 c), ?_, ?_⟩
  · intro b f g
    simp only
    rw [hβ b c f g (𝟙 c), Category.comp_id]
  · intro u hu
    funext f
    simpa using hu c f (𝟙 c)
