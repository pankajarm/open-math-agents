import OMAStatements.S_oeis_a072100_c2
import Mathlib.Data.Nat.Choose.Basic

open OMA.S_oeis_a072100_c2

private theorem mid (n : Nat) :
    Nat.choose n ((n+1)/2) = Nat.choose n (n/2) :=
  Nat.choose_symm_of_eq_add (by omega)

private theorem mixed (n j : Nat) :
    grid (n+1) (j+1) + grid n j =
      grid n (j+1) + grid (n+1) j + Nat.choose n ((n+j+1)/2) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      rfl
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      have c : grid n 0 = 1 := by cases n <;> rfl
      have h' := ih 1
      rw [show (n+1+0+1)/2 = n/2+1 by omega, Nat.choose_succ_succ']
      rw [show (n+0+1)/2 = (n+1)/2 by omega, mid] at h
      rw [show (n+1+1)/2 = n/2+1 by omega] at h'
      simp only [grid, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at h h' ⊢
      omega
    | succ j =>
      have h := ih j
      have h' := ih (j+2)
      rw [show (n+1+(j+1)+1)/2 = (n+j+1)/2+1 by omega, Nat.choose_succ_succ']
      rw [show (n+(j+2)+1)/2 = (n+j+1)/2+1 by omega] at h'
      simp only [grid, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at h h' ⊢
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a072100_c2.main := by
  refine ⟨mixed,rfl,?_⟩
  intro n
  have h := mixed n 0
  rw [Nat.add_zero n, mid, Nat.zero_add 1] at h
  change grid (n+1) 1 = grid n 1 + Nat.choose n (n/2)
  have c : grid n 0 = 1 := by cases n <;> rfl
  rw [c, show grid (n+1) 0 = 1 by rfl] at h
  omega
