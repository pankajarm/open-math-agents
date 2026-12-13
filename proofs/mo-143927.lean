import OMAStatements.S_mo_143927
import Mathlib
-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143927.main) := by
  intro h
  obtain ⟨a, ha⟩ := h 1 le_rfl ((MvPolynomial.X 0) ^ 2) ⟨fun _ _ => 1, by simp; ring⟩
  have := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) ha
  simp at this
  nlinarith [sq_nonneg (a 0)]
