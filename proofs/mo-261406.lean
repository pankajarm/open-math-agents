import OMAStatements.S_mo_261406
import Mathlib

open OMA.S_mo_261406 in
theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    have := congrFun h 2
    simpa [OMA.S_mo_261406.root] using this
  · intro k
    simp [OMA.S_mo_261406.pair, OMA.S_mo_261406.root]
  · intro k x y
    simp only [OMA.S_mo_261406.pair, OMA.S_mo_261406.reflect, OMA.S_mo_261406.root]
    simp
    ring
  · intro k x
    funext i
    simp only [OMA.S_mo_261406.pair, OMA.S_mo_261406.reflect, OMA.S_mo_261406.root]
    fin_cases i <;> simp <;> ring
