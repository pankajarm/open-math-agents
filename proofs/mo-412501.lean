import OMAStatements.S_mo_412501
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_412501.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact ⟨(C v.1, C v.2), by simp [OMA.S_mo_412501.evaluate]⟩
  · intro a b s
    simp [OMA.S_mo_412501.evaluate, OMA.S_mo_412501.sectionAction,
      OMA.S_mo_412501.fiberAction, eval_add, eval_mul]
  · rintro ⟨f, hf, heq⟩
    have h1 := heq 1 0 (0, 1)
    have h2 := hf (0, 1)
    simp only [OMA.S_mo_412501.fiberAction, OMA.S_mo_412501.sectionAction,
      mul_one, add_zero, map_zero, zero_add] at h1
    have h3 : (X : ℂ[X]) * (f (0, 1)).2 = 0 := by
      have := congrArg Prod.fst h1
      simpa using this
    have h4 : (f (0, 1)).2 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h X_ne_zero
      · exact h
    have h5 := congrArg Prod.snd h2
    simp [OMA.S_mo_412501.evaluate, h4] at h5

