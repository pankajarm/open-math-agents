import OMAStatements.S_mo_440562
import Mathlib
-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory

namespace X213e

open OMA.S_mo_440562

theorem kl (m₁ m₂ v : ℝ) (hv : 0 < v) : gaussianKL m₁ m₂ v = (m₁ - m₂) ^ 2 / (2 * v) := by
  set V : NNReal := ⟨v, hv.le⟩ with hV
  have hVv : (V : ℝ) = v := rfl
  have hV0 : V ≠ 0 := by
    intro h; have := congrArg (fun z : NNReal => (z : ℝ)) h; simp [hVv] at this; linarith
  set c : ℝ := (m₁ - m₂) / (2 * v) with hc
  have hpt : ∀ x, gaussPDF m₁ v x * Real.log (gaussPDF m₁ v x / gaussPDF m₂ v x) =
      gaussianPDFReal m₁ V x • (c * (2 * x - (m₁ + m₂))) := by
    intro x
    have hpre : 0 < 1 / Real.sqrt (2 * Real.pi * v) := by
      apply div_pos one_pos; apply Real.sqrt_pos.mpr; positivity
    have hq : gaussPDF m₁ v x / gaussPDF m₂ v x =
        Real.exp (-(x - m₁) ^ 2 / (2 * v) - -(x - m₂) ^ 2 / (2 * v)) := by
      rw [Real.exp_sub]
      simp only [gaussPDF]
      field_simp
    rw [hq, Real.log_exp, smul_eq_mul]
    simp only [gaussPDF, gaussianPDFReal, hVv, one_div, hc]
    congr 1
    field_simp
    ring
  unfold gaussianKL
  simp_rw [hpt]
  rw [← integral_gaussianReal_eq_integral_smul hV0]
  have hint : Integrable (fun x : ℝ => x) (gaussianReal m₁ V) :=
    (memLp_id_gaussianReal (μ := m₁) (v := V) 1).integrable le_rfl
  rw [integral_const_mul, integral_sub (hint.const_mul 2) (integrable_const _),
    integral_const_mul, integral_id_gaussianReal, integral_const]
  simp only [probReal_univ, one_smul, hc]
  field_simp
  ring

theorem sol : (∀ (m₁ m₂ v : ℝ), 0 < v →
      gaussianKL m₁ m₂ v = (m₁ - m₂) ^ 2 / (2 * v)) ∧
    (∀ (N : ℕ) (x b₁ b₂ σ : Fin N → ℝ) (dt : ℝ),
      0 < dt → (∀ k : Fin N, σ k ≠ 0) →
      ∑ k : Fin N, gaussianKL (x k + b₁ k * dt) (x k + b₂ k * dt) ((σ k) ^ 2 * dt) =
        (1 / 2 : ℝ) * ∑ k : Fin N, ((b₁ k - b₂ k) / σ k) ^ 2 * dt) := by
  refine ⟨kl, ?_⟩
  intro N x b₁ b₂ σ dt hdt hσ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hs : 0 < σ k ^ 2 := by have := hσ k; positivity
  rw [kl _ _ _ (by positivity)]
  have := hσ k
  field_simp
  ring

end X213e

theorem OMA.solution : type_of% @OMA.S_mo_440562.main := X213e.sol
