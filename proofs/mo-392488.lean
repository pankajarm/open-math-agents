import OMAStatements.S_mo_392488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392488.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y _ _ _ f g D hf hg hD h
    exact Continuous.ext_on hD hf hg h
  · intro G Y _ _ _ _ f g S hf hg cf cg hD h
    refine Continuous.ext_on hD hf hg ?_
    intro x hx
    obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    simp only [cf, cg]
    exact h y hy
  · intro K _ n g A B
    refine ⟨Matrix.trace_units_conj g A, Matrix.det_units_conj g A, ?_⟩
    show (_ * A * _).charpoly = _
    rw [Matrix.coe_units_inv]
    exact Matrix.charpoly_units_conj g A
  · intro G _ _ S hS
    refine hS.mono ?_
    intro x hx
    exact Set.mem_iUnion.2 ⟨1, x, hx, by simp⟩
