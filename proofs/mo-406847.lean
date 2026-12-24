import OMAStatements.S_mo_406847

theorem OMA.solution : type_of% @OMA.S_mo_406847.main := by
  intro e c t de dc he hc h0
  have h : HasDerivAt (fun z => c z * e z) (dc * e t + c t * de) t := hc.mul he
  rw [h.deriv]
  field_simp
