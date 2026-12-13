import OMAStatements.S_mo_480500
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_480500

theorem proj_apply' (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    proj θ x = x 0 * Real.cos θ + x 1 * Real.sin θ := rfl

theorem norm2' (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

theorem proj_le (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : |proj θ z| ≤ ‖z‖ := by
  rw [norm2', proj_apply']
  apply Real.abs_le_sqrt
  have h1 := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (z 0 * Real.sin θ - z 1 * Real.cos θ)]

theorem sol_aux (θ : ℝ) :
      Function.Surjective (proj θ) ∧
      (∀ (x y : EuclideanSpace ℝ (Fin 2)), |proj θ x - proj θ y| ≤ ‖x - y‖) ∧
      (∀ (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        x - y = t • unitDir θ → |proj θ x - proj θ y| = ‖x - y‖) := by
  have h1 := Real.sin_sq_add_cos_sq θ
  refine ⟨fun s => ⟨s • unitDir θ, ?_⟩, fun x y => ?_, fun x y t h => ?_⟩
  · rw [proj_apply']
    simp only [unitDir, PiLp.smul_apply, smul_eq_mul]
    simp
    linear_combination s * h1
  · rw [← map_sub]; exact proj_le θ (x - y)
  · rw [← map_sub, h, norm2', proj_apply']
    simp only [unitDir, PiLp.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : t * Real.cos θ * Real.cos θ + t * Real.sin θ * Real.sin θ = t := by
      linear_combination t * h1
    have e2 : (t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 = t ^ 2 := by
      linear_combination t ^ 2 * h1
    rw [e1, e2, Real.sqrt_sq_eq_abs]

end OMA.S_mo_480500

theorem OMA.solution : type_of% @OMA.S_mo_480500.main :=
  fun θ => OMA.S_mo_480500.sol_aux θ
