import OMAStatements.S_mo_481995

theorem OMA.solution : type_of% @OMA.S_mo_481995.main := by
  intro R _ _ v p t m hv hp hm ht
  have t0 : t ≠ 0 := by
    rintro rfl
    apply hp
    rw [← ht, zero_pow (by omega)]
  have key : ∀ n : ℕ, v (t ^ (n+1)) = ((n:ℤ)+1) * v t := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hv _ _ (pow_ne_zero _ t0) t0, ih]
      push_cast; ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hvp : v p = ((k:ℤ)+1) * v t := by rw [← ht]; exact key k
  refine ⟨⟨v t, by rw [hvp]; push_cast; ring⟩, ?_⟩
  intro h1
  rw [hvp] at h1
  have : ((k:ℤ)+1) ∣ 1 := ⟨v t, h1.symm⟩
  have := Int.le_of_dvd one_pos this
  omega
