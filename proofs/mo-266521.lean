import OMAStatements.S_mo_266521

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G _
  refine ⟨fun a => ⟨(Equiv.mulLeft a).bijective, (Equiv.mulRight a).bijective⟩,
    Equiv.inv G, Equiv.inv G, Equiv.inv G, fun a b => mul_inv_rev a b⟩
