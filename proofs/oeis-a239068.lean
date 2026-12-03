import OMAStatements.S_oeis_a239068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a239068.main := by
  refine ⟨?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide⟩ <;>
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    obtain ⟨h1, h2⟩ := hk
    interval_cases k <;> simp [OMA.S_oeis_a239068.powsum]
