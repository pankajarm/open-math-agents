import OMAStatements.S_mo_443885
import Mathlib
-- Credit: @pankajarm

namespace OMA.X215w7B

open MeasureTheory

theorem ptwise (α lam t : ℝ) (hl : 0 < lam) (ht : 0 < t) :
    t ^ (-α - 1) * (Real.exp (-t * lam) - 1) =
      lam ^ (α + 1) * ((lam * t) ^ (-α - 1) * (Real.exp (-(lam * t)) - 1)) := by
  rw [Real.mul_rpow hl.le ht.le]
  have h1 : lam ^ (α + 1) * lam ^ (-α - 1) = 1 := by
    rw [← Real.rpow_add hl]; norm_num
  have h2 : -t * lam = -(lam * t) := by ring
  rw [h2]
  calc t ^ (-α - 1) * (Real.exp (-(lam * t)) - 1)
      = (lam ^ (α + 1) * lam ^ (-α - 1)) * (t ^ (-α - 1) * (Real.exp (-(lam * t)) - 1)) := by
        rw [h1, one_mul]
    _ = _ := by ring

theorem part1 (α lam : ℝ) (hα : 0 < α) (hl : 0 ≤ lam) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (-α - 1) * (Real.exp (-t * lam) - 1)) =
        lam ^ α * ∫ u in Set.Ioi (0 : ℝ), u ^ (-α - 1) * (Real.exp (-u) - 1) := by
  rcases hl.lt_or_eq with hl | hl
  · have hc : (∫ t in Set.Ioi (0 : ℝ), t ^ (-α - 1) * (Real.exp (-t * lam) - 1)) =
        ∫ t in Set.Ioi (0 : ℝ), lam ^ (α + 1) *
          ((fun u : ℝ => u ^ (-α - 1) * (Real.exp (-u) - 1)) (lam * t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact ptwise α lam t hl ht
    have hs := integral_comp_mul_left_Ioi (fun u : ℝ => u ^ (-α - 1) * (Real.exp (-u) - 1)) 0 hl
    rw [hc, integral_const_mul, hs, mul_zero, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_add hl]
    norm_num
  · subst hl
    rw [Real.zero_rpow hα.ne', zero_mul]
    simp

theorem part2 (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (α s : ℝ) (lam u : Ω → ℝ) (hα : 0 < α)
      (hl : ∀ ω, 0 ≤ lam ω)
      (h1 : Integrable (fun ω => (1 + lam ω) ^ (s - 2 * α) * ((lam ω) ^ α * u ω) ^ 2) μ)
      (h2 : Integrable (fun ω => (1 + lam ω) ^ s * (u ω) ^ 2) μ) :
      (∫ ω, (1 + lam ω) ^ (s - 2 * α) * ((lam ω) ^ α * u ω) ^ 2 ∂μ) ≤
        ∫ ω, (1 + lam ω) ^ s * (u ω) ^ 2 ∂μ := by
  apply integral_mono h1 h2
  intro ω
  have l0 := hl ω
  have hp : 0 < 1 + lam ω := by linarith
  have e1 : ((lam ω) ^ α * u ω) ^ 2 = ((lam ω) ^ α) ^ 2 * (u ω) ^ 2 := by ring
  have e2 : ((lam ω) ^ α) ^ 2 = (lam ω) ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul l0]; ring_nf
  have le1 : (lam ω) ^ (2 * α) ≤ (1 + lam ω) ^ (2 * α) :=
    Real.rpow_le_rpow l0 (by linarith) (by linarith)
  have e3 : (1 + lam ω) ^ (s - 2 * α) * (1 + lam ω) ^ (2 * α) = (1 + lam ω) ^ s := by
    rw [← Real.rpow_add hp]; ring_nf
  have pos1 : 0 ≤ (1 + lam ω) ^ (s - 2 * α) := Real.rpow_nonneg hp.le _
  show (1 + lam ω) ^ (s - 2 * α) * ((lam ω) ^ α * u ω) ^ 2 ≤ (1 + lam ω) ^ s * (u ω) ^ 2
  rw [e1, e2, ← e3, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pos1
  exact mul_le_mul_of_nonneg_right le1 (sq_nonneg _)

end OMA.X215w7B

theorem OMA.solution : type_of% @OMA.S_mo_443885.main :=
  ⟨fun α lam hα _ hl => OMA.X215w7B.part1 α lam hα hl,
   fun Ω _ μ α s lam u hα _ hl h1 h2 => OMA.X215w7B.part2 Ω μ α s lam u hα hl h1 h2⟩
