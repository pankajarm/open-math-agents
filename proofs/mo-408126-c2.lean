import OMAStatements.S_mo_408126_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Ring

open OMA.S_mo_408126_c2

theorem OMA.solution : type_of% @OMA.S_mo_408126_c2.main := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro x y
    by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0 <;>
      simp [fake,dualMul,hx,hy]
  · exact ⟨(1,0),(0,1),by simp [fake]⟩
  · intro x y z
    exact (mul_assoc _ _ _).symm
  · let x : Mat := Matrix.of ![![0,1],![0,0]]
    let y : Mat := Matrix.of ![![0,0],![1,0]]
    refine ⟨x,y,1,?_⟩
    intro h
    simp only [one_mul] at h
    have eq : (x*y) 0 0 = (y*x) 0 0 := congrArg (fun z : Mat => z 0 0) h
    simp [Matrix.mul_apply,Fin.sum_univ_two,x,y] at eq
  intro O I A M _ _ _ _ r s L R unit act comm res m
  constructor
  · rintro ⟨hr,hc⟩
    refine ⟨fun U => L U (m U),⟨fun U => unit _ _,?_,?_⟩,?_⟩
    · intro U V h x
      rw [res,hr]
    · intro U x y
      refine ⟨act _ _ _ _,?_⟩
      rw [act,← comm,hc]
    · rintro f ⟨hf,_,hl⟩
      funext U
      apply LinearMap.ext
      intro x
      have e := (hl U x 1).1
      rw [mul_one,hf] at e
      exact e
  · rintro ⟨f,⟨hf,hr,hl⟩,_⟩
    constructor
    · intro U V h
      have e := hr U V h 1
      rw [map_one (r U V h),hf U,hf V] at e
      exact e
    · intro U x
      have a := (hl U x 1).1
      have b := (hl U 1 x).2
      rw [mul_one,hf] at a
      rw [one_mul,hf] at b
      exact a.symm.trans b
