import OMAStatements.S_mo_394064

theorem OMA.solution : type_of% @OMA.S_mo_394064.main := by
  intro n m hn hm
  refine ⟨Complex.isPrimitiveRoot_exp n hn, ?_⟩
  rw [← Complex.exp_nat_mul]
  congr 1
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  field_simp
