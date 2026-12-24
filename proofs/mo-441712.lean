import OMAStatements.S_mo_441712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441712.main := by
  intro a b c d u v hab hcd hu hv
  refine ⟨⟨((a+b)/2, (c+d)/2), ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; ring, by dsimp; ring⟩, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ ⟨_, _, _, _, h1, h2⟩
    dsimp at h1 h2
    have e1 := (mul_eq_zero.mp h1).resolve_left hu.ne'
    have e2 := (mul_eq_zero.mp h2).resolve_left hv.ne'
    ext <;> dsimp <;> linarith
  · rw [if_pos]
    positivity
