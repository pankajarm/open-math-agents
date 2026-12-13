import OMAStatements.S_mo_293635
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_293635.main := by
  intro Ω _ μ _ f hf hf2
  have hab : AEStronglyMeasurable (fun x => |f x|) μ := by
    simpa [Real.norm_eq_abs] using hf.norm
  have hI : Integrable (fun x => |f x|) μ := by
    refine Integrable.mono' ((integrable_const (1:ℝ)).add hf2) hab ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
    nlinarith [sq_abs (f x), sq_nonneg (|f x| - 1)]
  set I := ∫ x, |f x| ∂μ
  set F := ∫ x, (f x) ^ 2 ∂μ
  set m := μ.real Set.univ
  have hm : 0 ≤ m := measureReal_nonneg
  have hI0 : 0 ≤ I := integral_nonneg (fun x => abs_nonneg _)
  have key : ∀ t : ℝ, 0 ≤ F + t ^ 2 * m - 2 * t * I := by
    intro t
    have h1 : 0 ≤ ∫ x, ((f x) ^ 2 + t ^ 2 - 2 * t * |f x|) ∂μ :=
      integral_nonneg (fun x => by
        show 0 ≤ (f x) ^ 2 + t ^ 2 - 2 * t * |f x|
        nlinarith [sq_abs (f x), sq_nonneg (|f x| - t)])
    have i1 : Integrable (fun x => (f x) ^ 2 + t ^ 2) μ := hf2.add (integrable_const _)
    have i2 : Integrable (fun x => 2 * t * |f x|) μ := hI.const_mul _
    have e1 : ∫ x, ((f x) ^ 2 + t ^ 2 - 2 * t * |f x|) ∂μ
        = ∫ x, ((f x) ^ 2 + t ^ 2) ∂μ - ∫ x, 2 * t * |f x| ∂μ := integral_sub i1 i2
    have e2 : ∫ x, ((f x) ^ 2 + t ^ 2) ∂μ = F + ∫ x, t ^ 2 ∂μ :=
      integral_add hf2 (integrable_const _)
    have e3 : ∫ x, 2 * t * |f x| ∂μ = 2 * t * I := integral_const_mul _ _
    have e4 : ∫ x, t ^ 2 ∂μ = m * t ^ 2 := by simp [integral_const, m, smul_eq_mul]
    rw [e1, e2, e3, e4] at h1
    have : μ.real Set.univ = m := rfl
    linarith [this]
  have hsq : I ^ 2 ≤ m * F := by
    rcases hm.lt_or_eq with hpos | hzero
    · have := key (I / m)
      have e : F + (I / m) ^ 2 * m - 2 * (I / m) * I = F - I ^ 2 / m := by
        field_simp; ring
      rw [e] at this
      have : I ^ 2 / m ≤ F := by linarith
      rw [div_le_iff₀ hpos] at this
      linarith
    · rw [← hzero]
      rcases hI0.lt_or_eq with hIp | hIz
      · exfalso
        have := key ((F + 1) / I)
        rw [← hzero] at this
        have e : F + ((F + 1) / I) ^ 2 * 0 - 2 * ((F + 1) / I) * I = F - 2 * (F + 1) := by
          field_simp; ring
        rw [e] at this
        have hF : 0 ≤ F := integral_nonneg (fun x => sq_nonneg _)
        linarith
      · rw [← hIz]; simp
  have hF : 0 ≤ F := integral_nonneg (fun x => sq_nonneg _)
  rw [← Real.sqrt_mul hm]
  calc I = Real.sqrt (I ^ 2) := (Real.sqrt_sq hI0).symm
    _ ≤ Real.sqrt (m * F) := Real.sqrt_le_sqrt hsq
