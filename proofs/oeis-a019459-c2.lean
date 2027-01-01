import OMAStatements.S_oeis_a019459_c2
import Mathlib.Init

open OMA.S_oeis_a019459_c2

private theorem nonnegFour (n : Nat) : 0 ≤ expand 3 numerator n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 16
    · subst n
      decide +kernel
    have hp : 0 ≤ numerator n := by
      rw [numerator,if_neg h]
      omega
    rw [expand]
    split
    · next he =>
      have hi := ih (n-(3+1)) (by omega)
      omega
    · exact hp

private theorem posTwo (n : Nat) : 1 ≤ expand 1 (expand 3 numerator) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 2
    · have he : n = 0 ∨ n = 1 := by omega
      rcases he with rfl|rfl <;> decide +kernel
    rw [expand,if_pos (by omega : 1+1 ≤ n)]
    have hi := ih (n-(1+1)) (by omega)
    have hp := nonnegFour n
    omega

private theorem keep (d : Nat) {f : Nat → Int} (hf : ∀ n, 1 ≤ f n)
    (n : Nat) : 1 ≤ expand d f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hp := hf n
    rw [expand]
    split
    · next he =>
      have hi := ih (n-(d+1)) (by omega)
      omega
    · exact hp

theorem OMA.solution : type_of% @OMA.S_oeis_a019459_c2.main := by
  refine ⟨by decide +kernel,?_⟩
  have rise (n : Nat) : coeff n < coeff (n+1) := by
    have h := keep 8 (keep 5 (keep 2 posTwo)) (n+1)
    unfold coeff
    conv => rhs; rw [expand,if_pos (by omega : 0+1 ≤ n+1),Nat.add_sub_cancel]
    omega
  intro n
  refine ⟨rise n,?_⟩
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h := rise n
    omega
