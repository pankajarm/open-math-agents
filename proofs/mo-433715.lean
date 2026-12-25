import OMAStatements.S_mo_433715

theorem OMA.solution : type_of% @OMA.S_mo_433715.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hO hω hd hS
    constructor
    · intro h m hm j hj
      have h1 := hS m (d - j) (by omega) (by omega)
      have h2 : d - (d - j) = j := by omega
      rw [h2] at h1
      rw [← h1]
      exact h m hm (d - j) (by omega) (by omega)
    · intro h m hm i hi1 hi2
      rw [hS m i hi1 hi2]
      exact h m hm (d - i) (by omega)
  · intro d hd
    refine ⟨fun m i => if m = -1 ∧ i = d - 1 then 1 else 0,
      fun m i => if -m = -1 ∧ d - i = d - 1 then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro m i _ _
      rfl
    · intro m hm i _ _
      have : m ≠ -1 := by omega
      simp [this]
    · have : d - 1 = d - 1 := rfl
      simp
    · simp
  · intro m m' hm hm'
    omega
