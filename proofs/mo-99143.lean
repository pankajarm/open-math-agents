import OMAStatements.S_mo_99143

theorem OMA.solution : type_of% @OMA.S_mo_99143.main := by
  refine ⟨fun R M _ _ _ p q hpq hp => Module.mem_support_mono hpq hp, fun R M _ _ _ _ => ?_⟩
  have h : Module.support R M = PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) :=
    Module.support_eq_zeroLocus
  exact ⟨h, h ▸ PrimeSpectrum.isClosed_zeroLocus _⟩
