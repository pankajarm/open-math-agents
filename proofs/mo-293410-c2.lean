import OMAStatements.S_mo_293410_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Field.Defs

open OMA.S_mo_293410_c2

theorem OMA.solution : type_of% @OMA.S_mo_293410_c2.main := by
  intro K I X _ _ _ _ mul D ha hb hc f hf
  have mapL (l : List I) : wordVal mul f l = wordVal mul id (l.map f) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases l with
      | nil => rfl
      | cons j l => simpa only [wordVal,List.map_cons,id_eq] using congrArg (mul (f i)) ih
  constructor
  · refine ⟨wordVal mul f,⟨⟨rfl,?_,?_,?_⟩,fun _ => rfl⟩,?_⟩
    · intro l
      induction l with
      | nil => exact fun _ _ => rfl
      | cons i l ih =>
        cases l with
        | nil => exact hf i
        | cons j l => exact hb _ _ (hf i) ih
    · intro x
      obtain ⟨N,hN⟩ := hc x
      refine ⟨N,fun l hl => ?_⟩
      rw [mapL]
      exact hN _ (by simpa using hl)
    · intro a b ne nb
      induction a with
      | nil => contradiction
      | cons i a ih =>
        cases a with
        | nil => cases b with
          | nil => contradiction
          | cons j b => rfl
        | cons j a =>
          rw [List.cons_append,List.cons_append,wordVal,
            ← List.cons_append,ih (by simp),wordVal,ha]
    · rintro F ⟨hF,e⟩
      funext l
      induction l with
      | nil => exact hF.1
      | cons i l ih =>
        cases l with
        | nil => exact e i
        | cons j l =>
          have t := hF.2.2.2 [i] (j::l) (by simp) (by simp)
          simpa only [List.cons_append,List.nil_append,e,ih,wordVal] using t
  · intro Y _ _ m u h l
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases l with
      | nil => rfl
      | cons j l =>
        rw [wordVal,wordVal,h,ih]
