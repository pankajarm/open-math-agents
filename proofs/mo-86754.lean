import OMAStatements.S_mo_86754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86754.main := by
  intro a b N h F
  refine ⟨?_, ?_⟩
  · intro x
    have hp : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    show |x / Real.sqrt (1 + x ^ 2)| < 1
    rw [abs_div, abs_of_pos hp, div_lt_one hp]
    rw [Real.lt_sqrt (abs_nonneg x), sq_abs]
    linarith
  · apply (Set.finite_lt_nat N).subset
    intro n hn
    by_contra hc
    simp only [Set.mem_setOf_eq, not_lt] at hc
    apply hn
    simp [h n hc]
