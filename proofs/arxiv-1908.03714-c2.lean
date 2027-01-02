import OMAStatements.S_arxiv_1908_03714_c2
import Mathlib.Init

open OMA.S_arxiv_1908_03714_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714_c2.main := by
  intro A B D s t color P
  have shiftCode (x : Nat → A) (k : Nat) :
      code color (shift x k) = shift (code color x) k := by
    funext n
    simp [code, shift, Nat.add_assoc]
  refine ⟨?_, ?_, shiftCode, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, rfl⟩
    intro n
    exact Prod.ext (hx n) rfl
  · intro z hz
    constructor
    · intro n
      exact congrArg Prod.fst (hz n)
    · funext n
      apply Prod.ext
      · rfl
      · exact (congrArg Prod.snd (hz n)).symm
  · intro x y a b
    rw [← shiftCode, ← shiftCode]
    constructor
    · intro eq
      exact congrArg decode eq
    · exact congrArg (code color)
  · intro x y n h i hi
    unfold code
    rw [h i (by omega), h (i+1) (by omega)]
  · intro u v n h i hi
    exact congrArg Prod.fst (h i hi)
