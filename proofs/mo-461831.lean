import OMAStatements.S_mo_461831

theorem OMA.solution : type_of% @OMA.S_mo_461831.main := by
  refine ⟨fun n x => ?_, fun x => ?_⟩
  · unfold OMA.S_mo_461831.boundary
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h1 : (k + k + 1) % 2 = 1 := by omega
      have h2 : (k + k + 2) % 2 = 0 := by omega
      simp only [h1, h2]
      constructor
      · intro _; exact ⟨x, rfl⟩
      · intro _; simp
    · subst hk
      have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
      have h2 : (2 * k + 1 + 2) % 2 = 1 := by omega
      simp only [h1, h2]
      constructor
      · intro h; simp at h; exact ⟨0, by simp [h]⟩
      · rintro ⟨y, hy⟩; simp at hy; exact hy.symm
  · unfold OMA.S_mo_461831.boundary
    simp
