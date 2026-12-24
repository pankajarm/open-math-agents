import OMAStatements.S_mo_504470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504470.main := by
  intro C _ d s hd hs n
  ext x
  constructor
  · intro hx
    rw [AddMonoidHom.mem_ker] at hx
    refine ⟨s n x, ?_⟩
    have := hs n x
    rw [hx, map_zero, add_zero] at this
    exact this
  · rintro ⟨y, rfl⟩
    rw [AddMonoidHom.mem_ker]
    exact hd n y
