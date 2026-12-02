import OMAStatements.S_mo_251971
import Mathlib

/- For n = 0 the empty square is Latin, its table determinant is the empty determinant 1,
   which is the empty product (r = 0), so the hypotheses hold; but Fin 0 carries no group. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251971.main) := by
  intro h
  obtain ⟨σ, G, -⟩ := h 0 (fun i => i.elim0) ⟨fun i => i.elim0, fun j => j.elim0⟩
    ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by
      exact (Matrix.det_fin_zero).trans (by simp)⟩
  exact (@One.one _ G.toOne).elim0
