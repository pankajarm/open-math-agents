import OMAStatements.S_mo_270154
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_270154

theorem comm_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D S a : H →L[ℂ] H) :
    ‖(D + S) * a - a * (D + S)‖ ≤ ‖D * a - a * D‖ + 2 * ‖S‖ * ‖a‖ := by
  have e : (D + S) * a - a * (D + S) = (D * a - a * D) + (S * a - a * S) := by
    rw [add_mul, mul_add]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖S * a - a * S‖ ≤ 2 * ‖S‖ * ‖a‖ := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_mul_le S a
    have := norm_mul_le a S
    nlinarith [mul_comm ‖a‖ ‖S‖]
  linarith

theorem symm_path {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D S : H →L[ℂ] H) (hD : ∀ x y : H, inner ℂ (D x) y = inner ℂ x (D y))
    (hS : ∀ x y : H, inner ℂ (S x) y = inner ℂ x (S y)) (t : ℝ) (x y : H) :
    inner ℂ ((D + (t : ℂ) • S) x) y = inner ℂ x ((D + (t : ℂ) • S) y) := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, hD, hS, Complex.conj_ofReal]

end OMA.S_mo_270154

theorem OMA.solution : type_of% @OMA.S_mo_270154.main :=
  fun _ _ _ D S a => ⟨OMA.S_mo_270154.comm_bound D S a, OMA.S_mo_270154.symm_path D S⟩
