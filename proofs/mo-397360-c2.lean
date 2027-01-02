import OMAStatements.S_mo_397360_c2
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

open OMA.S_mo_397360_c2

theorem OMA.solution : type_of% @OMA.S_mo_397360_c2.main := by
  constructor
  · intro E G F _ _ _ _ _ _ W D br P S h ker A B K
    have c : circuit W D br A B = (0, -W.symm K) := by
      apply Prod.ext
      · simp [circuit,step]
      · simp [circuit,step,j,K,curvature,map_add,map_sub]
        module
    refine ⟨c,?_⟩
    rw [c]
    simp [project,ker]
  intro x
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v
    simp [frame,change]
    ring
  · intro s v
    simp [frame]
  · intro A t s
    rcases x with ⟨a,b,c⟩
    simp [flow,frame]
    repeat' apply And.intro
    all_goals ring
  · intro A B t
    rcases x with ⟨a,b,c⟩
    simp [flow,loop,frame,curvature,change,area]
    repeat' apply And.intro
    all_goals ring
  · simp [change,curvature]





