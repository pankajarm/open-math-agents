import OMAStatements.S_mo_479387_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_479387_c2

theorem OMA.solution : type_of% @OMA.S_mo_479387_c2.main := by
  have norm (z : ℂ) : (starRingEnd ℂ) z * z ≠ -1 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    intro e
    have he := congrArg Complex.re e
    simp at he
    linarith [Complex.normSq_nonneg z]
  refine ⟨?_, norm, ?_⟩
  · intro v
    simp [J, lift]
  intro a b c d ha hd hb
  simp [lift] at ha hd
  subst a
  subst d
  simp [lift] at hb
  subst b
  constructor
  · intro v
    simp [J, lift]
  · intro h
    have e := congrArg Prod.fst (h (1,0))
    simp [lift] at e
    apply norm c
    rw [mul_comm]
    apply neg_injective
    simpa using e
