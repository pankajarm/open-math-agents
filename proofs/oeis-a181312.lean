import OMAStatements.S_oeis_a181312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a181312.main := by
  intro k _
  rcases lt_or_ge (Real.log k) (OMA.S_oeis_a181312.gpf k : ℝ) with h | h
  · exact Or.inl h
  · exact Or.inr h
