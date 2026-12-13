import OMAStatements.S_mo_85591
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace OMA.X202W4H
open OMA.S_mo_85591

theorem pos_aux {X : Type} [MeasurableSpace X] (μ : Measure X)
    (ρ : BoundedMeasurable X →ₐ[ℝ] BoundedMeasurable X)
    (h2 : ∀ f g : BoundedMeasurable X, (f : X → ℝ) =ᵐ[μ] (g : X → ℝ) → ρ f = ρ g)
    (f : BoundedMeasurable X) (hf : ∀ᵐ x ∂μ, 0 ≤ (f : X → ℝ) x) (x : X) :
    0 ≤ (ρ f : X → ℝ) x := by
  obtain ⟨hfm, C, hC⟩ := f.2
  let g : BoundedMeasurable X := ⟨fun y => Real.sqrt ((f : X → ℝ) y),
    ⟨hfm.sqrt, Real.sqrt C, fun y => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) (hC y))⟩⟩
  have hgg : ((g * g : BoundedMeasurable X) : X → ℝ) =ᵐ[μ] (f : X → ℝ) := by
    filter_upwards [hf] with y hy
    show Real.sqrt ((f : X → ℝ) y) * Real.sqrt ((f : X → ℝ) y) = (f : X → ℝ) y
    exact Real.mul_self_sqrt hy
  rw [← h2 _ _ hgg, map_mul]
  show 0 ≤ (ρ g : X → ℝ) x * (ρ g : X → ℝ) x
  exact mul_self_nonneg _

theorem mono_aux {X : Type} [MeasurableSpace X] (μ : Measure X)
    (ρ : BoundedMeasurable X →ₐ[ℝ] BoundedMeasurable X)
    (h2 : ∀ f g : BoundedMeasurable X, (f : X → ℝ) =ᵐ[μ] (g : X → ℝ) → ρ f = ρ g)
    (f g : BoundedMeasurable X) (hfg : ∀ᵐ x ∂μ, (f : X → ℝ) x ≤ (g : X → ℝ) x) (x : X) :
    (ρ f : X → ℝ) x ≤ (ρ g : X → ℝ) x := by
  have h := pos_aux μ ρ h2 (g - f) (by
    filter_upwards [hfg] with y hy
    show 0 ≤ (g : X → ℝ) y - (f : X → ℝ) y
    linarith) x
  rw [map_sub] at h
  change 0 ≤ (ρ g : X → ℝ) x - (ρ f : X → ℝ) x at h
  linarith

end OMA.X202W4H

open OMA.S_mo_85591 OMA.X202W4H in
theorem OMA.solution : type_of% @OMA.S_mo_85591.main := by
  intro X _ μ ρ h1 h2
  refine ⟨fun f => h2 _ _ (h1 f), pos_aux μ ρ h2, mono_aux μ ρ h2, ?_⟩
  intro f c hf x
  have h := mono_aux μ ρ h2 f (algebraMap ℝ (BoundedMeasurable X) c) (by
    filter_upwards [hf] with y hy
    exact hy) x
  rw [AlgHom.commutes] at h
  exact h
