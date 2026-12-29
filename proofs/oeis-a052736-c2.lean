import OMAStatements.S_oeis_a052736_c2
import Mathlib

namespace OMA.P_oeis_a052736_c2
open OMA.S_oeis_a052736_c2 Finset PowerSeries

/-- The functional equation of the large Schroeder series. -/
lemma schroeder_eq :
    PowerSeries.mk (fun n => (largeSchroeder n : ℚ))
      = 1 + X * PowerSeries.mk (fun n => (largeSchroeder n : ℚ))
        + X * (PowerSeries.mk (fun n => (largeSchroeder n : ℚ))
          * PowerSeries.mk (fun n => (largeSchroeder n : ℚ))) := by
  ext n
  rcases n with _ | n
  · simp [largeSchroeder]
  · rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_mul]
    simp only [coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, zero_add]
    rw [largeSchroeder, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (largeSchroeder i : ℚ) * (largeSchroeder j : ℚ)) n,
      Fin.sum_univ_eq_sum_range (fun i => largeSchroeder i * largeSchroeder (n - i)) (n + 1)]
    push_cast
    rfl

theorem main' : ∃ root : PowerSeries ℚ,
    constantCoeff root = 1 ∧ root ^ 2 = 1 - C 6 * X + X ^ 2 ∧
      ∀ n : ℕ, 2 ≤ n → coeff n (C 2 * X * royalSeries)
        = coeff n (1 - C 3 * X - root - X * (1 - X - root)) := by
  have hS := schroeder_eq
  generalize hSdef : PowerSeries.mk (fun n => (largeSchroeder n : ℚ)) = S at hS
  refine ⟨1 - X - 2 * X * S, by simp, ?_, ?_⟩
  · simp only [map_ofNat]
    linear_combination (-4 * (X : PowerSeries ℚ)) * hS
  · intro n hn
    have key : C 2 * X * royalSeries
        = (1 - C 3 * X - (1 - X - 2 * X * S) - X * (1 - X - (1 - X - 2 * X * S)))
          + C (2 : ℚ) * X := by
      unfold royalSeries
      rw [hSdef]
      simp only [map_ofNat]
      ring
    rw [key, map_add, coeff_C_mul, coeff_X, if_neg (by omega)]
    simp

end OMA.P_oeis_a052736_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a052736_c2.main :=
  OMA.P_oeis_a052736_c2.main'
