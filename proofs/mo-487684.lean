import OMAStatements.S_mo_487684
import Mathlib
-- Credit: @pankajarm

namespace X215w2B

open MeasureTheory Filter Topology

theorem cutoff_lim {M E : Type} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : (M → E) →ₗ[ℝ] ℝ)
    (hT : ∀ ω : M → E, |T ω| ≤ ∫ x, ‖ω x‖ ∂μ) (ω : M → E) (C : ℝ)
    (hω : AEStronglyMeasurable (fun x => ‖ω x‖) μ) (hC : ∀ x, ‖ω x‖ ≤ C)
    (χ : ℕ → M → ℝ) (hm : ∀ n, Measurable (χ n)) (hb : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
    Tendsto (fun n => T (fun x => χ n x • ω x)) atTop (𝓝 (T ω)) := by
  have hD : ∀ n, T (fun x => χ n x • ω x) - T ω = T (fun x => (χ n x - 1) • ω x) := by
    intro n
    rw [← map_sub]
    congr 1
    funext x
    simp [sub_smul]
  have hbound : ∀ n, |T (fun x => χ n x • ω x) - T ω| ≤ ∫ x, |χ n x - 1| * ‖ω x‖ ∂μ := by
    intro n
    rw [hD]
    refine (hT _).trans (le_of_eq ?_)
    congr 1
    funext x
    rw [norm_smul, Real.norm_eq_abs]
  have hint : Tendsto (fun n => ∫ x, |χ n x - 1| * ‖ω x‖ ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
    · intro n
      exact (((hm n).sub measurable_const).abs.aestronglyMeasurable).mul hω
    · exact integrable_const C
    · intro n
      refine Eventually.of_forall (fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_norm]
      have h1 : |χ n x - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hb n x]
      calc |χ n x - 1| * ‖ω x‖ ≤ 1 * ‖ω x‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ C := by rw [one_mul]; exact hC x
    · refine Eventually.of_forall (fun x => ?_)
      have : Tendsto (fun n => |χ n x - 1| * ‖ω x‖) atTop (𝓝 (|(1:ℝ) - 1| * ‖ω x‖)) :=
        (((hl x).sub tendsto_const_nhds).abs).mul tendsto_const_nhds
      simpa using this
  rw [integral_zero] at hint
  have h0 : Tendsto (fun n => T (fun x => χ n x • ω x) - T ω) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hint
    rw [Real.norm_eq_abs]; exact hbound n
  have := h0.add_const (T ω)
  simpa using this

end X215w2B

open X215w2B in
theorem OMA.solution : type_of% @OMA.S_mo_487684.main := by
  intro M E F G _ μ _ _ _ T hT
  refine ⟨?_, ?_⟩
  · intro ω C _ hω hC χ₁ χ₂ hm1 hb1 hl1 hm2 hb2 hl2
    have h1 := cutoff_lim μ T hT ω C hω hC χ₁ hm1 hb1 hl1
    have h2 := cutoff_lim μ T hT ω C hω hC χ₂ hm2 hb2 hl2
    refine ⟨h1, ?_⟩
    have := h1.sub h2
    simpa using this
  · intro S_int d d_prev hS hd
    refine ⟨hS, fun η => ?_⟩
    rw [hd η, map_zero]
