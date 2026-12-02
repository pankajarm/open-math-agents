import OMAStatements.S_mo_402233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  have hsq : OMA.S_mo_402233.φ ^ 2 = OMA.S_mo_402233.φ + 1 := by
    unfold OMA.S_mo_402233.φ
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [h5]
  have key : ∀ k : ℕ, OMA.S_mo_402233.φ ^ (k + 2) =
      (Nat.fib (k + 2) : ℝ) * OMA.S_mo_402233.φ + (Nat.fib (k + 1) : ℝ) := by
    intro k
    induction k with
    | zero => simp [hsq, Nat.fib_two]
    | succ k ih =>
      rw [pow_succ, ih, Nat.fib_add_two (n := k + 1)]
      push_cast
      rw [Nat.fib_add_two (n := k)]
      push_cast
      nlinarith [hsq]
  refine ⟨fun h => ?_, fun k hk => ?_⟩
  · have := h 1 le_rfl
    simp [OMA.S_mo_402233.F, Nat.fib_two] at this
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [OMA.S_mo_402233.F, Nat.add_sub_cancel]
    exact key j
