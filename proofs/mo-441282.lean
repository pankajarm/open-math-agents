import OMAStatements.S_mo_441282
import Mathlib
-- Credit: @pankajarm

namespace OMA.X216w1H
open OMA.S_mo_441282 MeasureTheory

lemma dom_deriv {S E : Type} [MeasurableSpace S] (μ : Measure S) [AddCommGroup E] [Module ℝ E]
    (ω : E → E → E → ℝ) (f a b c : S → E) (h : DomDiffParam μ ω f a b c) :
    Integrable (fun s => dirDerivForm ω (f s) (a s) (b s) (c s)) μ ∧
    deriv (fun t : ℝ => donaldsonForm μ ω (fun s => f s + t • a s) b c) 0 =
      ∫ s, dirDerivForm ω (f s) (a s) (b s) (c s) ∂μ := by
  obtain ⟨nhd, F', bound, hn, hmeas, hint, hF'm, hb, hbi, hd⟩ := h
  have hint' : Integrable (fun s => ω (f s + (0:ℝ) • a s) (b s) (c s)) μ := by
    simpa only [zero_smul, add_zero] using hint
  obtain ⟨hI, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t s => ω (f s + t • a s) (b s) (c s)) (x₀ := (0:ℝ)) hn hmeas hint' hF'm hb hbi hd
  have hae : (fun s => F' 0 s) =ᵐ[μ] (fun s => dirDerivForm ω (f s) (a s) (b s) (c s)) := by
    filter_upwards [hd] with s hs
    have := hs 0 (mem_of_mem_nhds hn)
    exact this.deriv.symm
  refine ⟨hI.congr hae, ?_⟩
  have : deriv (fun t : ℝ => donaldsonForm μ ω (fun s => f s + t • a s) b c) 0 =
      ∫ s, F' 0 s ∂μ := hD.deriv
  rw [this]
  exact integral_congr_ae hae

end OMA.X216w1H

open OMA.S_mo_441282 OMA.X216w1H MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_441282.main := by
  intro S E _ μ _ _ ω f u v w h1 h2 h3
  obtain ⟨i1, d1⟩ := dom_deriv μ ω f u v w h1
  obtain ⟨i2, d2⟩ := dom_deriv μ ω f v u w h2
  obtain ⟨i3, d3⟩ := dom_deriv μ ω f w u v h3
  have key : extDerivDonaldson μ ω f u v w = ∫ s, extDerivForm ω (f s) (u s) (v s) (w s) ∂μ := by
    have i12 : Integrable (fun s => dirDerivForm ω (f s) (u s) (v s) (w s) - dirDerivForm ω (f s) (v s) (u s) (w s)) μ := i1.sub i2
    unfold extDerivDonaldson
    rw [d1, d2, d3, ← integral_sub i1 i2, ← integral_add i12 i3]
    rfl
  refine ⟨key, fun hz => ?_⟩
  rw [key]
  simp [hz]
