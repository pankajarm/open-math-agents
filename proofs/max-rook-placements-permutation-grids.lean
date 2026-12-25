import OMAStatements.S_max_rook_placements_permutation_grids
import Mathlib

theorem OMA.solution : type_of% @OMA.S_max_rook_placements_permutation_grids.main := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Equiv.Perm (Fin 15)))
    Finset.univ_nonempty OMA.S_max_rook_placements_permutation_grids.rookCount
  refine ⟨w, hw.symm, fun v => ?_⟩
  rw [← hw]
  exact Finset.le_sup (Finset.mem_univ v)
