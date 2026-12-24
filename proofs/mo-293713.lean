import OMAStatements.S_mo_293713

theorem OMA.solution : type_of% @OMA.S_mo_293713.main := by
  intro X f hb hone hdisj s a B hB
  constructor
  · intro h i hi
    obtain ⟨x, hx⟩ := hone i
    have hsum : ∑ j ∈ s, a j * f j x = a i := by
      rw [Finset.sum_eq_single i]
      · rw [hx, mul_one]
      · intro j _ hji
        rw [hdisj i j x (Ne.symm hji) (by rw [hx]; norm_num), mul_zero]
      · intro h'; exact absurd hi h'
    have := h x
    rwa [hsum] at this
  · intro h x
    by_cases hex : ∃ i ∈ s, f i x ≠ 0
    · obtain ⟨i, hi, hfi⟩ := hex
      have hsum : ∑ j ∈ s, a j * f j x = a i * f i x := by
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          rw [hdisj i j x (Ne.symm hji) hfi, mul_zero]
        · intro h'; exact absurd hi h'
      rw [hsum, abs_mul]
      calc |a i| * |f i x| ≤ |a i| * 1 := mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg _)
        _ ≤ B := by rw [mul_one]; exact h i hi
    · push Not at hex
      rw [Finset.sum_eq_zero (fun i hi => by rw [hex i hi, mul_zero])]
      simpa using hB
