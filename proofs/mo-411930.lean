import OMAStatements.S_mo_411930

theorem OMA.solution : type_of% @OMA.S_mo_411930.main := by
  refine ⟨1, 4, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  intro k hk
  interval_cases k <;> norm_num
