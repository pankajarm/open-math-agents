import OMAStatements.S_mo_496092_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open OMA.S_mo_496092_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_496092_c2.main := by
  intro A _ w f g m h hw hh hz hc
  let u := fun i => max (f i - m) 0
  let v := fun i => max (m - f i) 0
  have hu := mul_le_mul_of_nonneg_left (hc u (Or.inl rfl)) hh
  have hv := mul_le_mul_of_nonneg_left (hc v (Or.inr rfl)) hh
  have bound : ∀ i,
      h^2 * (w i * f i ^ 2) - (2*m*h^2) * (w i * f i) +
        4*h * (w i * u i * g i) + 4*h * (w i * v i * g i) ≤
        4 * (w i * g i ^ 2) + 2*h^2 * (w i * u i ^ 2) +
          2*h^2 * (w i * v i ^ 2) := by
    intro i
    have hs := mul_nonneg (hw i) (sq_nonneg (h*m))
    have hsu := mul_nonneg (hw i) (sq_nonneg (h * u i - 2 * g i))
    have hsv := mul_nonneg (hw i) (sq_nonneg (h * v i - 2 * g i))
    unfold u v
    rcases le_total (f i) m with ht | ht
    · rw [max_eq_right (sub_nonpos.mpr ht), max_eq_left (sub_nonneg.mpr ht)]
      unfold v at hsv
      rw [max_eq_left (sub_nonneg.mpr ht)] at hsv
      linarith only [hsv, hs]
    · rw [max_eq_left (sub_nonneg.mpr ht), max_eq_right (sub_nonpos.mpr ht)]
      unfold u at hsu
      rw [max_eq_left (sub_nonneg.mpr ht)] at hsu
      linarith only [hsu, hs]
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero] at hb
  linarith only [hb, hu, hv]
