import OMAStatements.S_mo_363689
import Mathlib

open WeierstrassCurve WeierstrassCurve.Affine in
theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  have hN : ∀ x y : ℚ, y ^ 2 + x * y = x ^ 3 - x ^ 2 + 8 * x - 6 →
      (y ≠ -y - x) → OMA.S_mo_363689.W.toAffine.Nonsingular x y := by
    intro x y he hy
    rw [nonsingular_iff, equation_iff]
    simp only [OMA.S_mo_363689.W]
    refine ⟨by linear_combination he, Or.inr (by intro h; apply hy; linear_combination h)⟩
  have hN' : OMA.S_mo_363689.W.toAffine.Nonsingular (3 / 4) (-3 / 8) := by
    rw [nonsingular_iff, equation_iff]
    simp only [OMA.S_mo_363689.W]
    norm_num
  refine ⟨?_, hN', hN 1 1 (by norm_num) (by norm_num), hN 1 (-2) (by norm_num) (by norm_num),
    hN 35 188 (by norm_num) (by norm_num), hN 35 (-223) (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_363689.W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  · exact Point.add_of_Y_eq rfl (by simp [OMA.S_mo_363689.W, negY]; norm_num)
  all_goals
    rw [Point.add_of_X_ne (by norm_num)]
    simp only [Point.some.injEq]
    simp [OMA.S_mo_363689.W, addX, addY, negAddY, negY, Affine.slope]
    norm_num
