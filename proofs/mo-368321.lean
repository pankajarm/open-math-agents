import OMAStatements.S_mo_368321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hT hTd
  refine ⟨?_, ?_⟩
  · have := hTd.exp
    rw [hT] at this
    exact this
  · have h1 := (hf x).exp.mul hg
    have e : Real.exp (f x) * (b + (g x)^2) = Real.exp (f x) * g x * g x + Real.exp (f x) * b := by ring
    rw [e]
    exact h1
