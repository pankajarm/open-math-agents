import OMAStatements.S_mo_376722

theorem OMA.solution : type_of% @OMA.S_mo_376722.main := by
  intro R M _ _ _ P hP s
  classical
  constructor
  · intro h
    induction s using Finset.induction_on with
    | empty => exact ⟨1, (Ideal.ne_top_iff_one P).mp hP.ne_top, by simp⟩
    | @insert x t hx ih =>
      obtain ⟨b, hb, hb'⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      obtain ⟨c, hc, hc'⟩ := h x (Finset.mem_insert_self x t)
      refine ⟨c * b, fun hm => (hP.mem_or_mem hm).elim hc hb, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [mul_comm, mul_smul, hc', smul_zero]
      · rw [mul_smul, hb' y hy, smul_zero]
  · rintro ⟨a, ha, h⟩ x hx
    exact ⟨a, ha, h x hx⟩
