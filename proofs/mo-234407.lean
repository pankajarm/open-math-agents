import OMAStatements.S_mo_234407

theorem OMA.solution : type_of% @OMA.S_mo_234407.main := by
  intro n hn y hy
  refine ⟨⟨y ^ n, ⟨pow_ne_zero n hy, sub_self _⟩, fun x hx => (sub_eq_zero.mp hx.2).symm⟩, ?_⟩
  have h : deriv (fun z : ℂ => z ^ n) y = (n : ℂ) * y ^ (n - 1) := by simp
  rw [h]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hy)
