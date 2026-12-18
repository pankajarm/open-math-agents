import OMAStatements.S_mo_406231
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_406231.main := by
  intro p hp
  apply (p.roots.toFinset.finite_toSet).subset
  intro x hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots hp).2 hx
