import OMAStatements.S_mo_247882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  refine ⟨fun x y u v hx hx1 hy hy1 hu hu1 hv hv1 => ?_, by norm_num⟩
  nlinarith [mul_nonneg hx hu, mul_nonneg hy hv, mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hu1), mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hv1)]
