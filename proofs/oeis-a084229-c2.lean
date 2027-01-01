import OMAStatements.S_oeis_a084229_c2
import Mathlib.Init

open OMA.S_oeis_a084229_c2

private theorem digits_mod (n : Nat) : digitSum n % 9 = n % 9 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digitSum]
    split
    · rfl
    · have hx := ih (n/10) (by omega)
      omega

private theorem sums_mod (m : Nat) :
    S m % 9 = (if m % 2 = 0 then 3 else 6) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [S]
    have hd := digits_mod (S k)
    split at ih <;> split <;> omega

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a084229_c2.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n-3, by omega⟩
    rw [b]
    have hm := sums_mod k
    have hd := digits_mod (S k)
    split at hm <;> split <;> constructor <;> omega
  · decide +kernel
