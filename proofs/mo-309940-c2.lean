import OMAStatements.S_mo_309940_c2
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic

open OMA.S_mo_309940_c2

private def balance (l : List Bool) : Int :=
  (l.map fun b => if b then (1:Int) else -1).sum

private theorem conserved (l : List Bool) (h : removable l) : balance l = 0 := by
  induction h with
  | nil => rfl
  | swap p q a b _ ih =>
    simp [balance] at ih ⊢
    omega
  | erase p q a _ ih =>
    cases a <;> simp [balance] at ih ⊢ <;> omega
  | insert p q a _ ih =>
    cases a <;> simp [balance] at ih ⊢ <;> omega

private def shell : List Factor :=
  [(0,true,[]), (5,true,[]), (4,true,[-18,19,20,-6]), (9,true,[19,20,-6]),
   (10,true,[-6]), (1,true,[-1]), (6,true,[9,-1]), (11,true,[22,23,-10,9,-1]),
   (8,true,[-14,-25,-24,23,-10,9,-1]), (7,true,[-11,-10,9,-1]),
   (3,true,[-3,-12,-11,-10,9,-1]), (2,true,[-2,-1])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_309940_c2.main := by
  refine ⟨rfl,?_,?_,shell,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h
    have e := conserved _ h
    have en : balance (shell.map fun t => t.2.1) ≠ 0 := by decide +kernel
    exact en e
