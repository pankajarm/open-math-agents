import OMAStatements.S_mo_309702_c2
import Mathlib

namespace P3_mo_309702

open Polynomial OMA.S_mo_309702_c2

lemma two : (2 : R) = 0 := by
  exact_mod_cast CharP.cast_eq_zero R 2

lemma cycles_are_boundaries (p : C2 R) (hp : ∀ s, d2 X p s = 0) :
    ∃ q : C1 R, p = d1 X q := by
  have e0 : X*(p 0 false false) + X*(p 1 false false) + X*(p 2 false false) = 0 := by
    have h := hp ![false, false, false]
    simp [d2, split, Fin.sum_univ_three] at h
    linear_combination h
  have e1 : X*(p 2 true false) + (p 0 false false) + (p 1 false false) = 0 := by
    have h := hp ![false, false, true]
    simp [d2, split, Fin.sum_univ_three] at h
    linear_combination h
  have e2 : X*(p 1 true false) + (p 0 false false) + (p 2 false false) = 0 := by
    have h := hp ![false, true, false]
    simp [d2, split, Fin.sum_univ_three] at h
    linear_combination h
  have e3 : (p 0 false true) + (p 1 true false) + (p 2 true false) = 0 := by
    have h := hp ![false, true, true]
    simp [d2, split, Fin.sum_univ_three] at h
    linear_combination h
  have e4 : X*(p 0 true false) + (p 1 false false) + (p 2 false false) = 0 := by
    have h := hp ![true, false, false]
    simp [d2, split, Fin.sum_univ_three] at h
    linear_combination h
  have e5 : (p 0 true false) + (p 1 false true) + (p 2 true false) = 0 := by
    have h := hp ![true, false, true]
    simp [d2, split, Fin.sum_univ_three] at h
    linear_combination h
  have e6 : (p 0 true false) + (p 1 true false) + (p 2 false true) = 0 := by
    have h := hp ![true, true, false]
    simp [d2, split, Fin.sum_univ_three] at h
    linear_combination h
  have e7 : (p 0 true true) + (p 1 true true) + (p 2 true true) = 0 := by
    have h := hp ![true, true, true]
    simp [d2, split, Fin.sum_univ_three] at h
    linear_combination h
  have f_0_0_0 : -X*(p 0 false true) + (p 0 false false) = 0 := by
    have h : X * (-X*(p 0 false true) + (p 0 false false)) = 0 := by linear_combination (1) * e0 + (X) * e1 + (X) * e2 + (X^2) * e3 + (-X^2*(p 0 false true) - X^2*(p 1 true false) - X^2*(p 2 true false) - X*(p 0 false false) - X*(p 1 false false) - X*(p 2 false false)) * two
    exact (mul_eq_zero.mp h).resolve_left X_ne_zero
  have f_0_1_0 : -(p 0 false true) + (p 0 true false) = 0 := by
    have h : X * (-(p 0 false true) + (p 0 true false)) = 0 := by linear_combination (1) * e1 + (1) * e2 + (X) * e3 + (1) * e4 + (-X*(p 0 false true) - X*(p 1 true false) - X*(p 2 true false) - (p 0 false false) - (p 1 false false) - (p 2 false false)) * two
    exact (mul_eq_zero.mp h).resolve_left X_ne_zero
  have f_1_0_0 : -X*(p 1 false true) + (p 1 false false) = 0 := by
    have h : X * (-X*(p 1 false true) + (p 1 false false)) = 0 := by linear_combination (1) * e0 + (X) * e1 + (X) * e4 + (X^2) * e5 + (-X^2*(p 0 true false) - X^2*(p 1 false true) - X^2*(p 2 true false) - X*(p 0 false false) - X*(p 1 false false) - X*(p 2 false false)) * two
    exact (mul_eq_zero.mp h).resolve_left X_ne_zero
  have f_1_1_0 : -(p 1 false true) + (p 1 true false) = 0 := by
    have h : X * (-(p 1 false true) + (p 1 true false)) = 0 := by linear_combination (1) * e1 + (1) * e2 + (1) * e4 + (X) * e5 + (-X*(p 0 true false) - X*(p 1 false true) - X*(p 2 true false) - (p 0 false false) - (p 1 false false) - (p 2 false false)) * two
    exact (mul_eq_zero.mp h).resolve_left X_ne_zero
  have f_2_0_0 : -X*(p 0 false true) - X*(p 1 false true) + (p 2 false false) = 0 := by
    have h : X * (-X*(p 0 false true) - X*(p 1 false true) + (p 2 false false)) = 0 := by linear_combination (1) * e0 + (X) * e2 + (X^2) * e3 + (X) * e4 + (X^2) * e5 + (-X^2*(p 0 false true) - X^2*(p 0 true false) - X^2*(p 1 false true) - X^2*(p 1 true false) - X^2*(p 2 true false) - X*(p 0 false false) - X*(p 1 false false) - X*(p 2 false false)) * two
    exact (mul_eq_zero.mp h).resolve_left X_ne_zero
  have f_2_0_1 : -(p 0 false true) - (p 1 false true) + (p 2 false true) = 0 := by linear_combination (1) * e3 + (1) * e5 + (1) * e6 + (-(p 0 false true) - (p 0 true false) - (p 1 false true) - (p 1 true false) - (p 2 true false)) * two
  have f_2_1_0 : -(p 0 false true) - (p 1 false true) + (p 2 true false) = 0 := by
    have h : X * (-(p 0 false true) - (p 1 false true) + (p 2 true false)) = 0 := by linear_combination (1) * e1 + (1) * e2 + (X) * e3 + (1) * e4 + (X) * e5 + (-X*(p 0 false true) - X*(p 0 true false) - X*(p 1 false true) - X*(p 1 true false) - X*(p 2 true false) - (p 0 false false) - (p 1 false false) - (p 2 false false)) * two
    exact (mul_eq_zero.mp h).resolve_left X_ne_zero
  have f_2_1_1 : -(p 0 true true) - (p 1 true true) + (p 2 true true) = 0 := by linear_combination (1) * e7 + (-(p 0 true true) - (p 1 true true)) * two
  refine ⟨![fun l => p 1 l true, fun l => p 0 l true, fun _ => 0], ?_⟩
  funext i a c
  fin_cases i <;> cases a <;> cases c
  · simp [d1, split]; linear_combination f_0_0_0
  · simp [d1, split]
  · simp [d1, split]; linear_combination f_0_1_0
  · simp [d1, split]
  · simp [d1, split]; linear_combination f_1_0_0
  · simp [d1, split]
  · simp [d1, split]; linear_combination f_1_1_0
  · simp [d1, split]
  · simp [d1, split]; linear_combination f_2_0_0
  · simp [d1, split]; linear_combination f_2_0_1
  · simp [d1, split]; linear_combination f_2_1_0
  · simp [d1, split]; linear_combination f_2_1_1

lemma nonboundary : ∃ z : C2 F, (∀ s, d2 0 z s = 0) ∧ ∀ b : C1 F, z ≠ d1 0 b := by
  refine ⟨fun _ a c => if a = true ∧ c = false then 1 else 0, ?_, ?_⟩
  · decide
  · decide

end P3_mo_309702

theorem OMA.solution : type_of% @OMA.S_mo_309702_c2.main :=
  ⟨P3_mo_309702.cycles_are_boundaries, P3_mo_309702.nonboundary⟩
