import OMAStatements.S_mo_271418
import Mathlib
-- Credit: @pankajarm
open Lean.Grind Std

theorem OMA.solution : type_of% @OMA.S_mo_271418.main := by
  intro K _ _ _ _ _ _ μ
  have c1 : ∀ u v : K, OMA.S_mo_271418.P u v ↔
      OMA.S_mo_271418.B u v ∨ OMA.S_mo_271418.TP u v := by
    intro u v
    simp only [OMA.S_mo_271418.P, OMA.S_mo_271418.B, OMA.S_mo_271418.TP]
    grind
  have c2 : ∀ u v : K, ¬(OMA.S_mo_271418.B u v ∧ OMA.S_mo_271418.TP u v) := by
    intro u v
    simp only [OMA.S_mo_271418.P, OMA.S_mo_271418.B, OMA.S_mo_271418.TP]
    grind
  have c3 : ∀ u v : K, OMA.S_mo_271418.Q u v → OMA.S_mo_271418.RB u v := by
    intro u v
    simp only [OMA.S_mo_271418.Q, OMA.S_mo_271418.B, OMA.S_mo_271418.RB]
    grind
  refine ⟨c1, c2, c3, ?_⟩
  intro h1 h2 h3 h4 h5
  have e1 := h1 c1 c2
  have e2 := h2 c3
  grind
