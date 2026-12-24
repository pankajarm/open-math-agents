import OMAStatements.S_mo_356080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356080.main := by
  refine ⟨fun f i j => if i = j then f i else 0, ?_, ?_, ?_, ?_⟩
  · intro f i; simp
  · intro f g; funext i j; simp only [Pi.add_apply]; split <;> simp
  · intro a f b i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · intro f i j h; simp [h]
