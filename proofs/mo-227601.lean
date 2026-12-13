import OMAStatements.S_mo_227601
import Mathlib
-- Credit: @pankajarm

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_227601.main := by
  refine ⟨fun κ => Cardinal.cantor κ, fun κ μ h => Cardinal.power_le_power_left two_ne_zero h, ?_⟩
  intro κ hκ
  exact ⟨Cardinal.lt_power_cof_ord hκ, Cardinal.lt_cof_ord_power hκ one_lt_two⟩
