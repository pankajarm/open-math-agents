import OMAStatements.S_mo_430368

theorem OMA.solution : type_of% @OMA.S_mo_430368.main := by
  intro f U z hU hz hre hf hζ h
  apply hf.eqOn_of_preconnected_of_eventuallyEq hζ hU hz
  have ho : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds hre] with w hw
  exact h w hw
