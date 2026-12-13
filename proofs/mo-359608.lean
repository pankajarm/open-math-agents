import OMAStatements.S_mo_359608
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_359608.main := by
  intro k V _ _ _
  refine ⟨fun v => ExteriorAlgebra.ι_sq_zero v, fun v w => ?_, fun n v σ => ?_⟩
  · exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)
  · have h := (ExteriorAlgebra.ιMulti k n).map_perm v σ
    rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply] at h
    rw [Units.smul_def] at h
    simpa [Function.comp_def, Units.smul_def, zsmul_eq_mul] using h
