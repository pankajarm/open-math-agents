import OMAStatements.S_mo_441174
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_441174.main := by
  intro G A _ _
  constructor
  · intro φ ψ h
    exact Abelianization.hom_ext φ ψ h
  · intro ψ
    exact ⟨Abelianization.lift ψ, by ext g; simp⟩
