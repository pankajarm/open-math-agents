import OMAStatements.S_mo_264923

theorem OMA.solution : type_of% @OMA.S_mo_264923.main := by
  intro V W _ _ _ _ _ _ d e r f hV hW hlt
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank ℂ (LinearMap.range f) ≤ Module.finrank ℂ W :=
    Submodule.finrank_le _
  have hk : Nat.choose (r+e) e - (e*d+1) ≤ Module.finrank ℂ (LinearMap.ker f) := by omega
  refine ⟨hk, ?_⟩
  intro hb
  rw [hb, finrank_bot] at hk
  omega
