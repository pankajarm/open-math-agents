import OMAStatements.S_arxiv_1805_05724_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Option

open OMA.S_arxiv_1805_05724_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_05724_c2.main := by
  intro I A B _ _ _ f g sf sg
  refine ⟨?_,?_,?_,?_⟩
  · intro i j r c
    have ww : wt (j.map f) = wt j := by cases j <;> rfl
    calc
      _ = mat f i r (j.map f) * mat f j (j.map f) c := by
        apply sum_eq_single (j.map f)
        · intro k _ ne
          simp [mat,ne]
        · simp
      _ = _ := by by_cases eq : r = i.map f <;> simp [mat,eq,ww]
  · intro r c
    cases r with
    | none => exact ⟨none,by cases c <;> simp [mat,wt]⟩
    | some a =>
      obtain ⟨i,rfl⟩ := sf a
      exact ⟨some i,by cases c <;> simp [mat,wt]⟩
  · intro part
    choose s hs using sf
    choose t ht using sg
    let u : A ≃ B := {
      toFun := fun a => g (s a)
      invFun := fun b => f (t b)
      left_inv := fun a => ((part _ _).mpr (ht (g (s a)))).trans (hs a)
      right_inv := fun b => ((part _ _).mp (hs (f (t b)))).trans (ht b) }
    have acts (i : I) : u (f i) = g i := (part _ _).mp (hs (f i))
    let e := Equiv.optionCongr u
    have act (i : Option I) : e (i.map f) = i.map g := by
      cases i with
      | none => rfl
      | some i => exact congrArg some (acts i)
    have w (c : Option A) : wt (e c) = wt c := by cases c <;> rfl
    refine ⟨e,fun i r c => ?_⟩
    unfold mat
    rw [← act,w]
    simp
  · rintro ⟨e,he⟩ i j
    have act (k : I) : e (some (f k)) = some (g k) := by
      by_contra ne
      have bad := he (some k) (some (f k)) none
      simp [mat,wt,ne] at bad
    have eq : (some (f i) = some (f j)) ↔ (some (g i) = some (g j)) := by
      rw [← act,← act,e.injective.eq_iff]
    simpa using eq
