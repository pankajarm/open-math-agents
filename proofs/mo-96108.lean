import OMAStatements.S_mo_96108
import Mathlib
-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96108.main) := by
  intro h
  obtain ⟨U, hU, hna⟩ := h ℕ (pure 0) inferInstance
  have h0 : ({0} : Set ℕ) ∈ U := hU (Filter.mem_pure.2 rfl)
  refine hna 0 ((U.unique (g := pure 0) (Filter.pure_le_iff.2 fun s hs => ?_)).symm)
  by_contra hn
  have := Filter.inter_mem hs h0
  rw [Set.inter_singleton_eq_empty.2 hn] at this
  exact U.empty_notMem this
