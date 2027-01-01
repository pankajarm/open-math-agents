import OMAStatements.S_oeis_a094540_c2
import Mathlib.Init

open OMA.S_oeis_a094540_c2

private theorem cycle (n : Nat) (hn : 1 ≤ n) : 2^(n+4) % 10 = (2^n : Nat) % 10 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Nat.pow_add, Nat.pow_succ]
    change 2^m * 2 * 16 % 10 = (2^m : Nat) * 2 % 10
    omega

private theorem digitCycle (n : Nat) (hn : 2 ≤ n) : digit (n+4) = digit n := by
  have h := cycle n (by omega)
  have h₁ := Nat.two_pow_pos n
  have h₂ := Nat.two_pow_pos (n+4)
  have hs : (2^(n+4)-1) % 10 = (2^n-1 : Nat) % 10 := by omega
  unfold digit
  rw [show n+4-1=n-1+4 by omega, Nat.mul_mod, cycle (n-1) (by omega), hs,
    ← Nat.mul_mod]

private theorem classify (n : Nat) (hn : n = 2 ∨ (3 ≤ n ∧ n % 2 = 1)) :
    (digit n == 6) = (n == 2 || n % 4 == 1) ∧
    (digit n == 8) = (n % 4 == 3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 6
    · have hh : n = 2 ∨ n = 3 ∨ n = 5 := by omega
      rcases hh with rfl | rfl | rfl <;> decide
    · have hi := ih (n-4) (by omega) (by omega)
      have hd : digit n = digit (n-4) :=
        by simpa [show n-4+4 = n by omega] using digitCycle (n-4) (by omega)
      rw [hd, show n % 4 = (n-4)%4 by omega]
      simpa [beq_eq_false_iff_ne.mpr (show n ≠ 2 by omega),
        beq_eq_false_iff_ne.mpr (show n-4 ≠ 2 by omega)] using hi

theorem OMA.solution : type_of% @OMA.S_oeis_a094540_c2.main := by
  intro L hall
  constructor
  · apply congrArg List.length
    apply List.filter_congr
    exact fun p hp => (classify p (hall p hp)).1
  · apply congrArg List.length
    apply List.filter_congr
    exact fun p hp => (classify p (hall p hp)).2
