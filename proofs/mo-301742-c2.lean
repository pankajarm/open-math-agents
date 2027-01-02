import OMAStatements.S_mo_301742_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_301742_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_301742_c2.main := by
  intro X I S H D Γ e d C B L hc hb comp hh bound diff
  dsimp only
  intro x y
  let a := fun i => Γ i x * D i x - Γ i y * D i y
  have term (i : I) (hi : i ∈ S) : |a i| ≤ 2 * B * C * e x y := by
    have he : a i = Γ i x * (D i x - D i y) + (Γ i x - Γ i y) * D i y := by
      unfold a
      ring
    rw [he]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul (bound i hi x).2 (diff i hi x y).1 (abs_nonneg _) hb
    have h₂ := mul_le_mul (diff i hi x y).2 (bound i hi y).1 (abs_nonneg _)
      ((abs_nonneg _).trans (diff i hi x y).2)
    linarith only [h₁, h₂]
  have hs := (abs_sum_le_sum_abs a S).trans (sum_le_sum term)
  rw [sum_const, nsmul_eq_mul] at hs
  have rewrite :
      H x - (∑ i ∈ S, Γ i x * D i x) - (H y - ∑ i ∈ S, Γ i y * D i y) =
      H x - H y - ∑ i ∈ S, a i := by
    unfold a
    rw [sum_sub_distrib]
    ring
  rw [rewrite]
  apply le_trans (abs_sub _ _)
  have hn : 0 ≤ C + (S.card : ℝ) * (2 * B * C) :=
    add_nonneg hc (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) hb) hc))
  have hdist := mul_le_mul_of_nonneg_left (comp x y) hn
  linarith only [hs, hh x y, hdist]
