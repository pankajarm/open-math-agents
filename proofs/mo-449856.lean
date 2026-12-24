import OMAStatements.S_mo_449856

theorem OMA.solution : type_of% @OMA.S_mo_449856.main := by
  intro A B _ _ d δ f g h k hf hg hgf hfg
  refine ⟨fun x hx => ⟨fun ⟨y, hy⟩ => ⟨g y - h x, ?_⟩, fun ⟨z, hz⟩ => ⟨f z, ?_⟩⟩, fun y hy => ⟨g y, ?_, k y, ?_⟩⟩
  · have h1 := hgf x
    rw [hx, map_zero, add_zero, ← hy, hg] at h1
    rw [map_sub, ← h1]; abel
  · rw [← hz, hf]
  · rw [← hg, hy, map_zero]
  · have h1 := hfg y
    rw [hy, map_zero, add_zero] at h1
    exact h1.symm
