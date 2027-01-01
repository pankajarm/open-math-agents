import OMAStatements.S_mo_503452_c2
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Defs

open OMA.S_mo_503452_c2

theorem OMA.solution : type_of% @OMA.S_mo_503452_c2.main := by
  intro R X _ _ _ _ F T hplus hscalar hsquare
  constructor
  · rintro ⟨U,aug,mul,nat⟩
    let a := (U (1,0)).1
    let b := (U (1,0)).2
    have sum : a + b = 1 := (aug 1 0).trans (add_zero _)
    have idem : a = a * a := by
      have h := congrArg Prod.fst (mul 1 0 1 0)
      simpa only [one_mul, zero_mul] using h
    have formula : ∀ x, T x = a • x + b • F x := by
      intro x
      simpa only [one_smul, zero_smul, add_zero] using nat x 1 0
    have zero : a * b = 0 := by
      have h := congrArg (fun t => a*t) sum
      rw [mul_add, mul_one, ← idem] at h
      exact add_left_cancel (h.trans (add_zero a).symm)
    rcases mul_eq_zero.mp zero with ha | hb
    · right
      rw [ha, zero_add] at sum
      funext x
      rw [formula, ha, sum, zero_smul, one_smul, zero_add]
    · left
      rw [hb, add_zero] at sum
      funext x
      rw [formula, hb, sum, one_smul, zero_smul, add_zero]
      rfl
  · rintro (rfl | rfl)
    · exact ⟨id, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    · refine ⟨Prod.swap, fun a b => add_comm b a, fun _ _ _ _ => rfl, ?_⟩
      intro x a b
      rw [hplus, hscalar, hscalar, hsquare, add_comm]
      rfl
