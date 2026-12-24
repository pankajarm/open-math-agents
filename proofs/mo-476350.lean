import OMAStatements.S_mo_476350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476350.main := by
  intro u a x f b hx hc ha hf
  have h := hf.div ha hx
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually_ne hx] with y hy
  simp only [Pi.div_apply]
  field_simp
