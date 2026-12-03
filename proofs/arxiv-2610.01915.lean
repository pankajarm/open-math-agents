import OMAStatements.S_arxiv_2610_01915

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_01915.main := by
  classical
  intro V _ _ H hH
  have : Fintype V := Fintype.ofFinite V
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ici, Subtype.exists]
  constructor
  · intro hx
    let s : Finset V := Finset.univ.filter fun y => y ∈ H ∧ y ≤ x
    have hxs : x ∈ s := by simp [s, hx]
    obtain ⟨v, hvs, hvmin⟩ := s.exists_minimal ⟨x, hxs⟩
    have hv_mem : v ∈ H ∧ v ≤ x := (Finset.mem_filter.mp hvs).2
    refine ⟨v, ⟨hv_mem.1, fun y hyH hyv => ?_⟩, hv_mem.2⟩
    have hys : y ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyH, hyv.trans hv_mem.2⟩
    exact hvmin hys hyv
  · rintro ⟨v, hv, hvx⟩
    exact hH hvx hv.prop
