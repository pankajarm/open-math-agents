import OMAStatements.S_mo_332122
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [f]
    ring_nf
  · intro x y hx hx1 hy hy1
    simp only [f]
    rw [max_eq_right (by linarith)]
    norm_num
  · simp only [f]
    norm_num
