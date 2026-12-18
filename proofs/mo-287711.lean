import OMAStatements.S_mo_287711

theorem OMA.solution : type_of% @OMA.S_mo_287711.main := by
  intro X _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ s
    exact ⟨fun h => h.isClosed, fun h => h.isSeqClosed⟩
  · intro _ s a
    exact mem_closure_iff_seq_limit
  · intro _ s h
    exact h.isClosed
  · intro _ s a ha
    exact mem_closure_iff_seq_limit.1 ha
