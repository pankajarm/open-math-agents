import OMAStatements.S_mo_437651
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_437651.main := by
  intro R _
  refine ⟨fun s => is_noetherian_subring_closure _ s.finite_toSet,
    fun s₁ s₂ => (Subring.closure_union _ _).symm, ?_⟩
  rw [eq_top_iff]
  intro r _
  have h : Subring.closure (({r} : Finset R) : Set R) ≤ ⨆ s : Finset R, Subring.closure (s : Set R) :=
    le_iSup (fun s : Finset R => Subring.closure (s : Set R)) {r}
  exact h (Subring.subset_closure (by simp))
