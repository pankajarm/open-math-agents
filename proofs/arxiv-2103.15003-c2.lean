import OMAStatements.S_arxiv_2103_15003_c2
import Mathlib

namespace W5_15003

theorem norm_phase (z : ℂ) (r : ℝ) : ‖z * Complex.exp ((r : ℂ) * Complex.I)‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

end W5_15003

open OMA.S_arxiv_2103_15003_c2 W5_15003 MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15003_c2.main := by
  intro n P g hP hg
  have hmeas : ∀ (t : ℝ) (x : Fin n → ℝ), AEStronglyMeasurable
      (fun ξ => g ξ * Complex.exp (((x ⬝ᵥ ξ + t * P ξ : ℝ) : ℂ) * Complex.I)) volume := by
    intro t x
    refine hg.aestronglyMeasurable.mul ?_
    have h1 : Measurable fun ξ : Fin n → ℝ => x ⬝ᵥ ξ + t * P ξ := by
      have : Continuous fun ξ : Fin n → ℝ => x ⬝ᵥ ξ := by fun_prop
      exact this.measurable.add (measurable_const.mul hP)
    exact (Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp h1).mul_const _)).aestronglyMeasurable
  refine ⟨fun t x => ?_, fun x => ?_⟩
  · unfold sol
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext ξ
    exact norm_phase _ _
  · unfold sol
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖g ξ‖)
      (Eventually.of_forall fun t => hmeas t x)
      (Eventually.of_forall fun t => Eventually.of_forall fun ξ => le_of_eq (norm_phase _ _))
      hg.norm (Eventually.of_forall fun ξ => ?_)
    have hc : Continuous fun t : ℝ =>
        g ξ * Complex.exp (((x ⬝ᵥ ξ + t * P ξ : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact hc.tendsto 0
