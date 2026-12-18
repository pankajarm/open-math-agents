import OMAStatements.S_mo_143402

theorem OMA.solution : type_of% @OMA.S_mo_143402.main := by
  intro V _ _ f
  refine ⟨fun v => ?_, fun C hC h => ?_⟩
  · have := f.le_opNorm v
    rwa [Real.norm_eq_abs] at this
  · exact f.opNorm_le_bound hC (fun v => by rw [Real.norm_eq_abs]; exact h v)
