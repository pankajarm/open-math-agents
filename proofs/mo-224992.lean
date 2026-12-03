import OMAStatements.S_mo_224992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224992.main := by
  refine ⟨ℕ, fun x y => x + y + 1, 0, 0, fun x y => y = x ∨ ∃ z w,
      x = y + z + 1 ∨ x = z + y + 1 ∨ x = z + y + 1 + w + 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; dsimp only; omega
  · intro x y z w h
    dsimp only at h ⊢
    rcases lt_trichotomy x z with hxz | hxz | hxz
    · right; refine ⟨z - x - 1, Or.inl ⟨by omega, by omega⟩⟩
    · left; omega
    · right; refine ⟨x - z - 1, Or.inr ⟨by omega, by omega⟩⟩
  · intro x y; dsimp only; omega
  · intro x y; dsimp only; omega
  · intro x y; exact Iff.rfl
