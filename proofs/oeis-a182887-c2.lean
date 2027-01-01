import OMAStatements.S_oeis_a182887_c2
import Mathlib.Init

open OMA.S_oeis_a182887_c2

private theorem shift (n : Nat) (h : Int) :
    marked true (n+1) h = marked false (n+1) h + marked false n h := by
  induction n using Nat.strongRecOn generalizing h with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 =>
      simp only [marked, paths, Bool.false_eq_true, if_false, if_true]
      omega
    | k+2 =>
      have A := ih (k+1) (by omega) h
      have B := ih (k+1) (by omega) (h+1)
      have C := ih k (by omega) h
      have D := ih k (by omega) (h-1)
      simp only [marked, Bool.false_eq_true, if_false, if_true] at A B C D ⊢
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a182887_c2.main := by
  refine ⟨shift, ?_⟩
  decide +kernel
