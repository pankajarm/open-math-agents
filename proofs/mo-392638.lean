import OMAStatements.S_mo_392638

theorem OMA.solution : type_of% @OMA.S_mo_392638.main := by
  intro A B C _ _ _ d e p hde htor
  refine ⟨⟨fun h b hb => h b ?_ hb, fun h b _ hb => h b hb⟩, ?_⟩
  · obtain ⟨a, ha⟩ := hb
    apply htor
    rw [← map_nsmul, ← ha, hde]
  · intro k hk hpk hp
    obtain ⟨m, rfl⟩ := hpk
    have hm : m ≠ 0 := by rintro rfl; simp at hk
    refine ⟨m, ⟨1, by rw [nsmul_eq_mul]; ring⟩, ?_⟩
    rintro ⟨a, ha⟩
    have h1 : m * ((p : ℤ) * a - 1) = 0 := by linear_combination ha
    rcases mul_eq_zero.mp h1 with h | h
    · exact hm h
    · have h2 : (p : ℤ) ∣ 1 := ⟨a, by linarith⟩
      have h3 : p ∣ 1 := by exact_mod_cast h2
      have := Nat.le_of_dvd one_pos h3
      omega
