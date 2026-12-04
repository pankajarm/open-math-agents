import OMAStatements.S_mo_207209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  intro f g c x a b hf hg hfx ha
  refine ⟨fun z => ?_, ?_, mul_ne_zero ha (Real.exp_pos _).ne'⟩
  · constructor
    · intro h
      have h2 : (f z - c) * Real.exp (g z) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exact absurd h3 (Real.exp_pos _).ne'
    · intro h
      rw [h]; ring
  · have h1 := ((hf.sub_const c).mul hg.exp).const_add c
    have h2 : a * Real.exp (g x) + (f x - c) * (Real.exp (g x) * b) = a * Real.exp (g x) := by
      rw [hfx]; ring
    rw [h2] at h1
    exact h1

