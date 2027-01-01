import OMAStatements.S_oeis_a146955_c2
import Mathlib.Init

open OMA.S_oeis_a146955_c2

private theorem pairSum (n k : Nat) :
    terms n 1 k = 2*(2^(k+1) - 2 + (k : Int)*((k : Int)+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms,ih]
    simp only [Int.one_pow,Int.natCast_succ]
    rw [Int.pow_succ 2 (k+1)]
    grind

private theorem atOne (n : Nat) (hn : 0 < n) :
    terms n 1 (n-1) = 2*(2^n-2+((n : Int)-1)*(n : Int)) := by
  rw [pairSum,Nat.sub_add_cancel hn]
  have h : ((n-1 : Nat) : Int) = (n : Int)-1 := by omega
  rw [h]
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a146955_c2.main := by
  intro n hn
  rw [scaled,atOne n hn]
  rw [show (1 : Int)+1 = 2 by decide]
  grind
