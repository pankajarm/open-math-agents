import OMAStatements.S_mo_219223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  refine ⟨fun x hx i j hij => lt_trans hε (hx i j hij), fun h => ?_⟩
  have hm : (![0, ε / 2] : Fin 2 → ℝ) ∈ OMA.S_mo_219223.config 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Real.dist_eq, abs_of_pos]
  have := h hm 0 1 (by decide)
  simp [Real.dist_eq] at this
  rw [abs_of_pos (by linarith)] at this
  linarith
