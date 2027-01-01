import OMAStatements.S_mo_437898_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_437898_c2

theorem OMA.solution : type_of% @OMA.S_mo_437898_c2.main := by
  intro K inst
  constructor
  · intro a b c d t
    unfold denominator middle
    ring
  intro A B C D u v hu hv
  obtain ⟨u0,u1,ur⟩ := hu
  obtain ⟨v0,v1,vr⟩ := hv
  dsimp only [middle]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [u0,v0,one_mul]
  · rw [u1,v1,u0,v0]
    ring
  · rw [ur 0,vr 0]
    simp only [Nat.zero_add, u0, v0, u1, v1]
    ring
  · rw [ur 1,vr 1,ur 0,vr 0]
    simp only [Nat.zero_add, u0, v0, u1, v1]
    ring
  intro n
  rw [ur (n+2), vr (n+2), ur (n+1), vr (n+1), ur n, vr n]
  ring
