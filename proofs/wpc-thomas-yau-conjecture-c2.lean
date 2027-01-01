import OMAStatements.S_wpc_thomas_yau_conjecture_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_wpc_thomas_yau_conjecture_c2

theorem OMA.solution : type_of% @OMA.S_wpc_thomas_yau_conjecture_c2.main := by
  intro a g ha ht hw
  constructor
  · intro t hp x
    obtain ⟨hc, _, _, _, hxx, htime⟩ := hw t hp x
    apply mul_left_cancel₀ (show (g t x).ch ≠ 0 by linarith)
    rw [← mul_assoc, htime]
    linarith
  · intro ε he
    obtain ⟨T, hT⟩ := ht ε he
    refine ⟨max T 0, ?_⟩
    intro t hp x
    have ht0 := le_trans (le_max_right T 0) hp
    obtain ⟨_, hc, hy, hl, _, _⟩ := hw t ht0 x
    rw [mul_pow, hc] at hl
    have hlt : a t ^ 2 < ε ^ 2 := by
      nlinarith [ha t ht0, hT t (le_trans (le_max_left T 0) hp)]
    nlinarith [sq_nonneg ((g t x).sh * (g t x).dx)]
