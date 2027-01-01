import OMAStatements.S_mo_496148_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_496148_c2

theorem OMA.solution : type_of% @OMA.S_mo_496148_c2.main := by
  intro X I J inst A B hB hA ε hε
  let t := ε / (ε + B + 1)
  have hden : 0 < ε + B + 1 := by linarith
  have ht : 0 < t := div_pos hε hden
  have hlt : t < 1 := (div_lt_one hden).2 (by linarith)
  have heq : t * (ε + B + 1) = ε := div_mul_cancel₀ _ hden.ne'
  have hs : 0 < t^2 := pow_pos ht _
  have hsmall : t^2 * B < ε := by
    have hb : t^2 ≤ t := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hb hB
    have hp := mul_pos ht hε
    linarith
  refine ⟨t, ht, hlt, ?_⟩
  intro x u v i j
  dsimp only
  have hr : normalComponent (fun y w a b => t * A y w a b) x u v i j =
      t^2 * normalComponent A x u v i j := by
    unfold normalComponent
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨hr, ?_, ?_⟩
  · rw [hr, abs_mul, abs_of_pos hs]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hA x u v i j) hs.le) hsmall
  · rw [hr, mul_eq_zero]
    exact or_iff_right hs.ne'
