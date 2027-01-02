import OMAStatements.S_mo_228748_c2
import Mathlib.CategoryTheory.Iso
import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_228748_c2

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_228748_c2.main := by
  intro C _ _ add S T M K W H a d i j nz ta td exactM wedge expK expH
  have z {A B D : C} (h : B ⟶ D) : (0 : A ⟶ B) ≫ h = 0 := by
    have t := add (0 : A ⟶ B) 0 h
    rw [zero_add] at t
    exact add_left_cancel (t.symm.trans (add_zero _).symm)
  have kills {A B D : C} {f : A ⟶ B} (three : f+f+f=0) (h : B ⟶ D)
      (two : (f ≫ h) + (f ≫ h) = 0) : f ≫ h = 0 := by
    have t := congrArg (fun g : A ⟶ B => g ≫ h) three
    change (f+f+f) ≫ h = (0 : A ⟶ B) ≫ h at t
    rwa [add, add, two, zero_add, z] at t
  have zeroM (n) (f : M ⟶ H n) : f = 0 := by
    obtain ⟨g,rfl⟩ := exactM n f (kills ta f (expH S n _))
    exact kills td g (expH M n _)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e⟩
    obtain ⟨r,⟨_,hr⟩,_⟩ := wedge M 0 (𝟙 M)
    have h := kills ta (j ≫ e.hom) (expK _)
    apply nz
    calc
      a = a ≫ j ≫ e.hom ≫ e.inv ≫ r := by simp [hr]
      _ = (a ≫ j ≫ e.hom) ≫ e.inv ≫ r := by simp only [Category.assoc]
      _ = 0 := by rw [h,z]
  · intro n
    constructor
    · intro f g eq
      exact (wedge (H n) (i ≫ g) 0).unique
        ⟨eq, zeroM n (j ≫ f)⟩ ⟨rfl,zeroM n (j ≫ g)⟩
    · intro f
      obtain ⟨g,hg,_⟩ := wedge _ f 0
      exact ⟨g,hg.1⟩
  · intro n m u f
    exact (Category.assoc i f u).symm
