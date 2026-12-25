import OMAStatements.S_mo_447341

namespace OMA.S_mo_447341.Sol1

theorem rec {R : Type} [CommRing R] (n : ℕ) (α β : R) :
    OMA.S_mo_447341.symChar (n + 1) α β = α * OMA.S_mo_447341.symChar n α β + β ^ (n + 1) := by
  unfold OMA.S_mo_447341.symChar
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
  ring

theorem geo {R : Type} [CommRing R] (m : ℕ) (α β : R) :
    (α - β) * OMA.S_mo_447341.symChar m α β = α ^ (m + 1) - β ^ (m + 1) := by
  induction m with
  | zero => simp [OMA.S_mo_447341.symChar]
  | succ k ih =>
    rw [rec]
    linear_combination α * ih

theorem two_sum (m : ℕ) : ∑ j ∈ Finset.range (m + 1), (2 * (j : ℤ)) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

end OMA.S_mo_447341.Sol1

open OMA.S_mo_447341.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_447341.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ m hm α β
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [rec (k + 1), rec k]
    ring
  · intro R _ m α β
    exact geo m α β
  · intro R _ α β T
    simp only
    ring
  · intro m
    rw [Finset.sum_sub_distrib, two_sum]
    simp
    ring
