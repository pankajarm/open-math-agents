import OMAStatements.S_mo_447455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447455.main := by
  intro n
  have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
  have h3 : (n : ℚ) + 2 + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_447455.alpha]
    field_simp
    ring
  · simp only [OMA.S_mo_447455.beta]
    ring
  · simp only [OMA.S_mo_447455.gamma]
    ring
