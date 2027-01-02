import OMAStatements.S_arxiv_2110_07001_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open OMA.S_arxiv_2110_07001_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_07001_c2.main := by
  intro H B K _ _ _ _ D χ T F α β law ann fourier norm
  classical
  have vanish (b : B) (hb : b ∉ D) : (∑ x, χ x b) = 0 := by
    have h : ¬ ∀ x, χ x b = 1 := fun h => hb ((ann b).mpr h)
    obtain ⟨a,ha⟩ := not_forall.mp h
    have e : χ a b * (∑ x, χ x b) = ∑ x, χ x b := by
      rw [mul_sum]
      simp_rw [← law]
      exact Fintype.sum_bijective (fun x => a+x)
        ⟨fun _ _ he => add_left_cancel he, fun y => ⟨-a+y, by simp⟩⟩
        _ _ (fun _ => rfl)
    exact (mul_eq_zero.mp (show (χ a b - 1) * (∑ x, χ x b) = 0 by
      rw [sub_mul, e, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr ha)
  simp_rw [fourier]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [← sum_subset (f := fun b => (∑ x, χ x b) * F b) (subset_univ D) (fun b _ hb => by rw [vanish b hb, zero_mul])]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro b hb
  simp_rw [(ann b).mp hb]
  simp [← mul_assoc, norm]
