import OMAStatements.S_mo_100876

theorem OMA.solution : type_of% @OMA.S_mo_100876.main := by
  intro f
  refine ⟨fun n => (Finset.range (n + 1)).sup f, ?_, ?_⟩
  · intro m n hmn
    refine Finset.sup_mono ?_
    intro x hx
    simp only [Finset.mem_range] at *
    omega
  · intro n
    exact Finset.le_sup (Finset.self_mem_range_succ n)
