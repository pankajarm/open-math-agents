import OMAStatements.S_mo_227524

theorem OMA.solution : type_of% @OMA.S_mo_227524.main := by
  intro p χ H h hp hc formula
  subst formula
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  have hpc : 0 < p - χ := by linarith [hc.2]
  have hfr : (1 - χ) / (p - χ) < 1 := by
    rw [div_lt_one hpc]; linarith
  have : 0 < Real.log p / 2 * (1 - (1 - χ) / (p - χ)) := by
    apply mul_pos (by linarith) (by linarith)
  linarith
