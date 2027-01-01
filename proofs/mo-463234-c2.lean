import OMAStatements.S_mo_463234_c2
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_463234_c2

theorem OMA.solution : type_of% @OMA.S_mo_463234_c2.main := by
  intro R M _ _ _ x q d _ onto compat ker reg sep init
  have faithful (i : Nat) (a : R i) (ha : ∀ m : M i, a • m = 0) : a = 0 := by
    induction i with
    | zero => exact init a ha
    | succ i ih =>
      have div (n : Nat) : ∃ b, a = x i ^ n * b ∧ (∀ m : M (i+1), b • m = 0) := by
        induction n with
        | zero => exact ⟨a,by rw [pow_zero,one_mul],ha⟩
        | succ n hn =>
          obtain ⟨b,e,hb⟩ := hn
          have eq : q i b = 0 := by
            apply ih
            intro u
            obtain ⟨v,rfl⟩ := onto i u
            rw [← compat,hb,map_zero]
          obtain ⟨c,hc⟩ := (ker i b).mp eq
          refine ⟨c,?_,?_⟩
          · rw [e,hc,pow_succ,mul_assoc]
          · intro m
            apply reg
            rw [← mul_smul,← hc,hb]
      apply sep i
      intro n
      obtain ⟨b,e,_⟩ := div n
      exact ⟨b,e⟩
  intro i
  refine ⟨faithful i,?_⟩
  intro T _ f surj annihilates
  refine ⟨?_,surj⟩
  intro a b hab
  apply sub_eq_zero.mp
  apply faithful i
  apply annihilates
  rw [map_sub,hab,sub_self]
