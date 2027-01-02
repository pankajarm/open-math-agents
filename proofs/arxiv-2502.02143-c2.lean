import OMAStatements.S_arxiv_2502_02143_c2
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2502_02143_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02143_c2.main := by
  intro A C D _ _ _ B v w u k p good symm hu hv hw ok bridge
  let q : Lat A →+ ℤ × ℤ := {
    toFun x := (-x.1,p x.2.2+x.1*p v)
    map_zero' := by simp
    map_add' := by
      intro x y
      apply Prod.ext <;> simp <;> ring }
  have split : splitPair (shift B u k (0,0,v)) (0,0,w) := by
    refine ⟨q, ?_, ?_⟩ <;> simp [q,shift,hv,hw]
  refine ⟨split,bridge _ ok ?_ ?_ ?_ split⟩
  · let g : Lat A → Lat A := fun x =>
      (x.1+B u x.2.2-k*x.2.1,x.2.1,x.2.2-x.2.1 • u)
    have left : Function.LeftInverse g (shift B u k) := by
      rintro ⟨a,b,x⟩
      simp [g,shift,map_smul,hu]
      ring
    have right : Function.RightInverse g (shift B u k) := by
      rintro ⟨a,b,x⟩
      simp [g,shift,map_smul,hu]
      ring
    exact ⟨left.injective,right.surjective⟩
  · rintro ⟨a,b,x⟩ ⟨c,d,y⟩
    simp [shift,add_smul]
    constructor
    · ring
    · abel
  · rintro ⟨a,b,x⟩ ⟨c,d,y⟩
    simp [form,shift,map_smul,hu,symm x u]
    ring
