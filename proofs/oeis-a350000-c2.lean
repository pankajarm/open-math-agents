import OMAStatements.S_oeis_a350000_c2
import Mathlib.Init

open OMA.S_oeis_a350000_c2

private theorem counts (a b t p k : Nat) :
    (run a b t p k).1 + 5*b*k = t + k*(10*p+a) + 5*b*k*k ∧
    (run a b t p k).2 = p+k*b := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    obtain ⟨hx,hy⟩ := ih
    simp only [run]
    constructor <;> grind

private theorem formula (a b t p k : Nat) :
    cells a b t p k + 5*b*k = t+p + k*(10*p+a+b) + 5*b*k*k := by
  obtain ⟨hx,hy⟩ := counts a b t p k
  unfold cells
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a350000_c2.main := by
  constructor
  · intro a b t p k
    refine ⟨formula _ _ _ _ _, ?_⟩
    unfold cells
    simp only [run]
    omega
  · intro k
    have h := formula 0 0 0 1 k
    grind
