import OMAStatements.S_mo_336394

theorem OMA.solution : type_of% @OMA.S_mo_336394.main := by
  intro L p q hq
  refine ⟨rfl, ?_⟩
  intro h
  simp only [Prod.mk_mul_mk, one_mul, zero_mul, Prod.mk.injEq] at h
  exact hq (h.1.trans h.2.symm)
