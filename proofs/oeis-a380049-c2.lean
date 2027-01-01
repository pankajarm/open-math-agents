import OMAStatements.S_oeis_a380049_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a380049_c2

private theorem step (n : Nat) : diff (n+2) = diff (n+1) + sign (n+2) := by
  simp [diff, total]

private theorem parity (n : Nat) : diff (n+1) % 2 = (n : Int) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step]
    unfold sign
    split <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a380049_c2.main := by
  intro n
  refine ⟨?_,?_,?_⟩
  · induction n with
    | zero => rfl
    | succ n ih =>
      change a n + diff (n+1) = _
      rw [ih]
      have hd : diff (n+1) = diff n + (if n+1 = 1 then 0 else sign (n+1)) := rfl
      have hm : moment (n+1) = moment n +
          (if n+1 = 1 then 0 else ((n+1 : Nat) : Int) * sign (n+1)) := rfl
      rw [hd,hm]
      split <;> grind
  · change a (n+1) + diff (n+2) - 2*a (n+1) + a n = _
    rw [step, show a (n+1) = a n + diff (n+1) by rfl]
    omega
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [show a (n+2) = a (n+1) + diff (n+2) by rfl, total]
      have hp := parity (n+1)
      rw [Int.add_emod, ih, hp, ← Int.add_emod]
