import OMAStatements.S_mo_454805_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open OMA.S_mo_454805_c2

theorem OMA.solution : type_of% @OMA.S_mo_454805_c2.main := by
  classical
  intro G V E F _ _ _ _ v e f turn g hg hEuler he hlink hturn hrev L
  have h1 : L 1 = 2 - 2 * g := by
    simp [L, lef, fixed]
    omega
  have hother (a : G) (ha : a ≠ 1) : (∀ d, e a d ≠ d) ∧ 0 ≤ L a := by
    have hfree (d : E × Bool) : e a d ≠ d := by
      intro h
      apply ha
      apply he
      rw [map_one]
      apply Equiv.ext
      intro x
      change e a x = x
      induction hlink d x with
      | refl => exact h
      | @tail u w _ step ih =>
        rcases step with hstep | hstep
        · rw [hstep, hturn, ih]
        · rw [hstep, hrev, ih]
    refine ⟨hfree, ?_⟩
    unfold L lef
    apply sub_nonneg.mpr
    apply le_trans _ (show (0:ℤ) ≤ fixed (v a) + fixed (f a) by unfold fixed; omega)
    apply Finset.sum_nonpos
    intro i _
    rw [if_neg (hfree (i,false))]
    split <;> decide
  refine ⟨h1, hother, ?_⟩
  intro Q _ q l hl
  apply (injective_iff_map_eq_one q).mpr
  intro a ha
  by_contra hne
  have ht : L a = L 1 := by rw [hl, Function.comp_apply, Function.comp_apply, ha, map_one]
  have hn := (hother a hne).2
  omega
