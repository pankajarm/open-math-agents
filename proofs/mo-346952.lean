import OMAStatements.S_mo_346952
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346952.main) := by
  intro h
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ Empty
  obtain ⟨L, Γ, H, -, -, ⟨e⟩⟩ := h 0 Empty
  let := L.group
  let := L.topologicalSpace
  exact (e.toEquiv.symm (Quotient.mk _ 1)).elim
