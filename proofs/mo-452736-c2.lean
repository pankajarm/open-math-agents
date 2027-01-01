import OMAStatements.S_mo_452736_c2
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring

open OMA.S_mo_452736_c2

theorem OMA.solution : type_of% @OMA.S_mo_452736_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp [action]
  · intro a b c d e f h
    have h₀ := congrFun h (1,0)
    have h₁ := congrFun h (0,1)
    simp [action] at h₀ h₁
    omega
  · intro a b c d e f
    funext x
    apply Prod.ext
    · simp only [Function.comp_apply, action]
      ring
    · simp only [Function.comp_apply, action]
      ring
  · intro a b c d e f x
    apply Prod.ext <;> simp [action] <;> ring
  · intro a b c x
    apply Prod.ext <;> simp [action] <;> ring
