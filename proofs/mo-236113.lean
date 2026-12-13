import OMAStatements.S_mo_236113

/-! All three facts are in Mathlib's `IsAlgClosed` API. -/

theorem OMA.solution : type_of% @OMA.S_mo_236113.main :=
  fun K _ _ => ⟨inferInstance, IsAlgClosed.splits, fun p hp => IsAlgClosed.exists_root p hp⟩
