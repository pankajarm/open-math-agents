import OMAStatements.S_mo_358900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358900.main := by
  constructor
  · intro a
    constructor
    · intro h n m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have := h n k
      exact (mul_eq_zero.mp this).resolve_left (Nat.cast_add_one_ne_zero k)
    · intro h n m
      rw [h n (m+1) (Nat.succ_pos m), mul_zero]
  · intro a L R n
    cases n with
    | zero => simp [L, R]
    | succ k =>
      simp only [L, R, Nat.add_sub_cancel]
      push_cast
      ring
