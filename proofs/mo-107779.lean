import OMAStatements.S_mo_107779
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_107779.main := by
  refine ⟨fun x => by simp, fun x => ?_⟩
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]
  constructor <;> linarith
