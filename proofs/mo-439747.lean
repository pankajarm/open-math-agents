import OMAStatements.S_mo_439747

theorem OMA.solution : type_of% @OMA.S_mo_439747.main := by
  intro W A _ _ T f _
  constructor
  · intro h
    refine ⟨fun x _ => f x, fun x => rfl, ?_⟩
    intro x y n m
    have := h n y
    rw [map_sub, sub_eq_zero] at this
    simp only [map_add, this]
  · rintro ⟨F, hF0, hF⟩ n x
    have key : ∀ z, F z n = f z + F 0 n := by
      intro z
      have h1 := hF z 0 n (-n)
      have h2 := hF 0 0 n (-n)
      rw [add_neg_cancel, hF0] at h1 h2
      have h3 : F z n - F 0 n = f z := by
        rw [← add_sub_add_right_eq_sub (F z n) (F 0 n) (F 0 (-n)), ← h1, ← h2]
        simp [map_add]
      rw [← h3]; abel
    have h4 := hF 0 x n 0
    rw [add_zero, hF0, zero_add, key] at h4
    rw [map_sub, sub_eq_zero]
    rw [add_comm (F 0 n)] at h4
    exact add_right_cancel h4
