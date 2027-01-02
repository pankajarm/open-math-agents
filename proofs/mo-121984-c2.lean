import OMAStatements.S_mo_121984_c2
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.NormNum

open OMA.S_mo_121984_c2

theorem OMA.solution : type_of% @OMA.S_mo_121984_c2.main := by
  have cut (X Y : List Profile) : mass (X ++ Y) = mass X + mass Y := by
    induction X with
    | nil => simp [mass]
    | cons x xs ih => simp only [List.cons_append,mass,ih,add_assoc]
  have times (p q : Profile) : weight (prod p q) = weight p * weight q := by
    simp only [weight,prod,Nat.cast_mul,div_mul_div_comm]
  have row (p : Profile) (Y : List Profile) : mass (Y.map (prod p)) = weight p * mass Y := by
    induction Y with
    | nil => simp [mass]
    | cons y ys ih => simp only [List.map_cons,mass,ih,times,mul_add]
  refine ⟨?_,cut,?_,?_,?_,?_⟩
  · intro X Y h
    induction h with
    | nil => rfl
    | cons x h ih => simp only [mass,ih]
    | swap x y L => simp only [mass]; rw [add_left_comm]
    | trans _ _ ih ie => exact ih.trans ie
  · intro X Y
    induction X with
    | nil => simp [cross,mass]
    | cons x xs ih =>
      change mass (Y.map (prod x) ++ cross xs Y) = _
      rw [cut,row,ih,mass,add_mul]
  · intro X
    induction X with
    | nil => simp [truncate,mass]
    | cons x xs ih =>
      change mass ((1,1)::truncate xs) = _
      simp [mass,weight,ih,add_comm]
  · norm_num [mass,weight]
  · norm_num [mass,weight,truncate]
