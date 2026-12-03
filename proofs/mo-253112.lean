import OMAStatements.S_mo_253112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253112.main := by
  intro a b c d
  refine ⟨?_, ?_⟩
  · intro s t hs ht
    unfold OMA.S_mo_253112.energy
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      [skip; skip; skip; skip] <;>
      cases abs_cases (b + c) <;> nlinarith
  · rcases le_total 0 (b + c) with h | h
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      unfold OMA.S_mo_253112.energy
      rw [abs_of_nonneg h]; ring
    · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      unfold OMA.S_mo_253112.energy
      rw [abs_of_nonpos h]; ring
