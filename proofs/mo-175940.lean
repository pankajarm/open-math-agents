import OMAStatements.S_mo_175940

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175940.main) := by
  intro hmain
  let k := ULift ℚ
  have h1 := (hmain k k).1 (k × k)
  rcases h1 with ⟨I, _, ⟨e⟩⟩
  have hrank : Module.finrank k (k × k) = Module.finrank k I := e.finrank_eq
  have h2 : Module.finrank k (k × k) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hle : Module.finrank k I ≤ 1 := by
    have := Submodule.finrank_le I
    rwa [Module.finrank_self] at this
  omega
