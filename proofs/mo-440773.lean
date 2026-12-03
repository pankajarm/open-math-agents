import OMAStatements.S_mo_440773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f hf
  have hs := ConnectedComponents.surjective_coe (α := X)
  refine (Set.finite_range (fun c : ConnectedComponents X => f (Classical.choose (hs c)))).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(x : ConnectedComponents X), ?_⟩
  have e := Classical.choose_spec (hs (x : ConnectedComponents X))
  rw [ConnectedComponents.coe_eq_coe] at e
  simp only
  symm
  apply hf
  rw [e]
  exact mem_connectedComponent
