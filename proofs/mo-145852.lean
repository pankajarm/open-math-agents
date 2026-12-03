import OMAStatements.S_mo_145852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  refine ⟨fun i => ?_, forall_congr' fun i => ?_⟩
  · have := hx i
    rw [sub_add_cancel, one_div, inv_inv]
  · have := hx i
    rw [sub_nonneg, le_div_iff₀ this, one_mul]
