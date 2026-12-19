import OMAStatements.S_mo_144257
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace OMA.S_mo_144257

lemma pt_bound (x y p : ℝ) (hp : 2 ≤ p) :
    ENNReal.ofReal (|x - y| ^ p) ≤
      ENNReal.ofReal ((2 * |x|) ^ p) + ENNReal.ofReal ((2 * |y|) ^ p) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp0 : 0 ≤ p := by linarith
  have h1 : |x - y| ≤ max (2 * |x|) (2 * |y|) := by
    rcases le_total |x| |y| with h | h
    · have := abs_sub x y
      exact le_max_of_le_right (by linarith)
    · have := abs_sub x y
      exact le_max_of_le_left (by linarith)
  have h2 : |x - y| ^ p ≤ (max (2 * |x|) (2 * |y|)) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 hp0
  rcases le_total (2 * |x|) (2 * |y|) with h | h
  · rw [max_eq_right h] at h2
    have : 0 ≤ (2 * |x|) ^ p := by positivity
    linarith
  · rw [max_eq_left h] at h2
    have : 0 ≤ (2 * |y|) ^ p := by positivity
    linarith

lemma meas_g (p : ℝ) : Measurable (fun x : ℝ => ENNReal.ofReal ((2 * |x|) ^ p)) := by
  fun_prop

theorem main_proof : ∀ (μ ν : ℝ → ℝ) (p : ℝ), 2 ≤ p →
  (⨆ (f : ℝ × ℝ → ℝ) (_ : admissible μ ν f),
    ∫⁻ z, ENNReal.ofReal (|z.1-z.2| ^ p) ∂joint f) ≤
  (∫⁻ x, ENNReal.ofReal ((2*|x|)^p) ∂law μ) +
  (∫⁻ y, ENNReal.ofReal ((2*|y|)^p) ∂law ν) := by
  intro μ ν p hp
  refine iSup₂_le fun f hf => ?_
  obtain ⟨_, _, h1, h2, _⟩ := hf
  calc ∫⁻ z, ENNReal.ofReal (|z.1-z.2| ^ p) ∂joint f
      ≤ ∫⁻ z, (ENNReal.ofReal ((2 * |z.1|) ^ p) + ENNReal.ofReal ((2 * |z.2|) ^ p)) ∂joint f :=
        lintegral_mono fun z => pt_bound z.1 z.2 p hp
    _ = (∫⁻ z, ENNReal.ofReal ((2 * |z.1|) ^ p) ∂joint f) +
        ∫⁻ z, ENNReal.ofReal ((2 * |z.2|) ^ p) ∂joint f :=
        lintegral_add_left ((meas_g p).comp measurable_fst) _
    _ = _ := by
        rw [← h1, ← h2, lintegral_map (meas_g p) measurable_fst,
          lintegral_map (meas_g p) measurable_snd]

end OMA.S_mo_144257

theorem OMA.solution : type_of% @OMA.S_mo_144257.main := OMA.S_mo_144257.main_proof
