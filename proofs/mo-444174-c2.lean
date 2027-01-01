import OMAStatements.S_mo_444174_c2
import Mathlib.Init

open OMA.S_mo_444174_c2

private theorem higherTerms (a b : Rat) (k : Nat) (p : List Rat) :
    integralFrom a b k (negDerivFrom (k+1) p) =
      evalFrom a (k+1) p - evalFrom b (k+1) p := by
  induction p generalizing k with
  | nil =>
    simp only [integralFrom, negDerivFrom, evalFrom]
    grind
  | cons c cs ih =>
    have hk : ((k+1 : Nat) : Rat) ≠ 0 := fun he => Nat.succ_ne_zero k (Rat.natCast_eq_zero_iff.mp he)
    have he : -((k+1 : Nat) : Rat) * c / ((k+1 : Nat) : Rat) = -c := by
      rw [show -((k+1 : Nat) : Rat) * c = (-c) * ((k+1 : Nat) : Rat) by grind,
        Rat.mul_div_cancel hk]
    rw [negDerivFrom, integralFrom, he, ih, evalFrom, evalFrom]
    grind

theorem OMA.solution : type_of% @OMA.S_mo_444174_c2.main := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro a b p
  have h : codiffIntegral a b p = evalFrom a 0 p - evalFrom b 0 p := by
    unfold codiffIntegral
    cases p with
    | nil => simp only [List.tail_nil, negDerivFrom, integralFrom, evalFrom]; grind
    | cons c cs =>
      simp only [List.tail_cons, evalFrom, Rat.pow_zero]
      rw [higherTerms]
      grind
  refine ⟨h, ?_⟩
  constructor <;> intro <;> grind
