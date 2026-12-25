import OMAStatements.S_mo_475632

open OMA.S_mo_475632 in
theorem OMA.solution : type_of% @OMA.S_mo_475632.main := by
  intro A B C D _ _ _ _ m n o d e f g r h k l hge hf hg
  refine ⟨?_, ?_⟩
  · intro x y
    have h1 := hf x y
    have h2 := hg (f x) (f y)
    simp only [second, AddMonoidHom.comp_apply, map_add]
    rw [← hge, ← h1, ← h2, map_sub]
    abel
  · funext x y
    simp only [second, AddMonoidHom.comp_apply, map_add]
    abel
