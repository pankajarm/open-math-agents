import OMAStatements.S_mo_368178
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368178.main) := by
  intro h
  have := h 3 (SimpleGraph.fromRel (fun x y : Fin 3 => x = 0 ∨ y = 0))
    (Equiv.swap 0 1) (by unfold OMA.S_mo_368178.greedy OMA.S_mo_368178.remainingDegree; decide)
    (Equiv.refl _)
    (by unfold OMA.S_mo_368178.majorizes OMA.S_mo_368178.remainingDegree; decide)
  revert this
  unfold OMA.S_mo_368178.majorizes OMA.S_mo_368178.remainingDegree
  decide
