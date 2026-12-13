import OMAStatements.S_mo_280625
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_280625.main := by
  intro G F _ _ n ρ
  refine ⟨Subalgebra.centralizer F (Set.range (fun g => (ρ g : Matrix (Fin n) (Fin n) F))), ?_⟩
  ext φ
  rw [Subalgebra.coe_centralizer, Set.mem_centralizer_iff]
  constructor
  · intro h g
    exact h _ ⟨g, rfl⟩
  · rintro h m ⟨g, rfl⟩
    exact h g
