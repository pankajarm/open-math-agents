import OMAStatements.S_mo_449424
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_449424.main := by
  intro X Y _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x y x' y'
    unfold OMA.S_mo_449424.crossRatio
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm (dist x x'), mul_comm (dist x y')]
    · rw [dist_comm x' x, dist_comm y' y, dist_comm x' y, dist_comm y' x, mul_comm (dist y x')]
    · rw [inv_div, dist_comm x y', dist_comm y y', dist_comm x x', dist_comm y x']
  · intro x y x' y' z' h1 h2
    unfold OMA.S_mo_449424.crossRatio
    have a : dist x y' ≠ 0 := dist_ne_zero.2 h1
    have b : dist y y' ≠ 0 := dist_ne_zero.2 h2
    rw [div_mul_div_comm]
    rw [show dist x x' * dist y y' * (dist x y' * dist y z') =
        (dist x x' * dist y z') * (dist x y' * dist y y') by ring,
      show dist x y' * dist y x' * (dist x z' * dist y y') =
        (dist x z' * dist y x') * (dist x y' * dist y y') by ring]
    exact mul_div_mul_right _ _ (mul_ne_zero a b)
  · intro f c hc hf x y x' y'
    unfold OMA.S_mo_449424.crossRatio
    simp only [hf]
    have : c * c ≠ 0 := by positivity
    rw [show c * dist x x' * (c * dist y y') = (dist x x' * dist y y') * (c * c) by ring,
      show c * dist x y' * (c * dist y x') = (dist x y' * dist y x') * (c * c) by ring]
    exact mul_div_mul_right _ _ this
