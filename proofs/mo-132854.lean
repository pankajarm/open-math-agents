import OMAStatements.S_mo_132854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hω hη hJ hK
  refine ⟨?_, ?_⟩
  · intro e f h
    have h1 : 0 ≤ ω e (J e) := by
      by_cases he : e = 0
      · subst he; simp
      · exact (hω e he).le
    have h2 : 0 ≤ η f (K f) := by
      by_cases hf : f = 0
      · subst hf; simp
      · exact (hη f hf).le
    rcases h with he | hf
    · linarith [hω e he]
    · linarith [hη f hf]
  · intro e₁ e₂ f₁ f₂
    rw [hJ, hK]

