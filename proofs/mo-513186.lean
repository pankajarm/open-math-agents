import OMAStatements.S_mo_513186

open OMA.S_mo_513186 in
theorem OMA.solution : type_of% @OMA.S_mo_513186.main := by
  have h1 : ∀ n, emptyAfterInvertingTwo (test n) := by
    intro n
    refine ⟨n+1, ?_⟩
    show 2^(n+1) * 1 % 2^(n+1) = 2^(n+1) * 0 % 2^(n+1)
    simp only [Nat.mul_one, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
  refine ⟨h1, ?_⟩
  intro Center Chart inside eq hcov hemp hsub H
  obtain ⟨p0, -⟩ := H 0 (h1 0)
  obtain ⟨i, hi⟩ := hcov p0
  obtain ⟨k, hk⟩ := hemp i
  obtain ⟨p, hp⟩ := H k (h1 k)
  have h2 : 2^k * 1 % 2^(k+1) = 2^k * 0 % 2^(k+1) := hp i (hsub p0 p ▸ hi) _ _ hk
  have hpos : 0 < 2^k := Nat.two_pow_pos k
  have hsucc : 2^(k+1) = 2^k * 2 := Nat.pow_succ ..
  rw [Nat.mul_one, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h2
  omega
