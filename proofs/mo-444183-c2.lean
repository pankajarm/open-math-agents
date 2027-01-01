import OMAStatements.S_mo_444183_c2
import Mathlib

open Filter MeasureTheory Set
open scoped ContDiff

namespace MO444183C2

/-- The real exponential, viewed as a complex-valued function on the line. -/
noncomputable def psi : ℝ → ℂ := fun x => ((Real.exp x : ℝ) : ℂ)

theorem hasDerivAt_psi (x : ℝ) : HasDerivAt psi (psi x) x :=
  (Real.hasDerivAt_exp x).ofReal_comp

theorem deriv_psi : deriv psi = psi := funext fun x => (hasDerivAt_psi x).deriv

theorem contDiff_psi : ContDiff ℝ ∞ psi :=
  Complex.ofRealCLM.contDiff.comp Real.contDiff_exp

theorem norm_psi (x : ℝ) : ‖psi x‖ = Real.exp x := by
  simp [psi, abs_of_pos (Real.exp_pos x)]

theorem not_integrable_sq : ¬ Integrable (fun x => ‖psi x‖ ^ 2) := by
  intro h
  have hsub : Ici (0 : ℝ) ⊆ {a : ℝ | (1 : ℝ) ≤ ‖psi a‖ ^ 2} := by
    intro x hx
    have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
    have : (1 : ℝ) ≤ Real.exp x ^ 2 := one_le_pow₀ h1
    simpa [norm_psi] using this
  have hfin : volume {a : ℝ | (1 : ℝ) ≤ ‖psi a‖ ^ 2} < ⊤ :=
    h.measure_ge_lt_top (by norm_num)
  have : volume (Ici (0 : ℝ)) < ⊤ := lt_of_le_of_lt (measure_mono hsub) hfin
  rw [Real.volume_Ici] at this
  exact absurd this (by simp)

end MO444183C2

theorem OMA.solution : type_of% @OMA.S_mo_444183_c2.main := by
  refine ⟨fun _ => 0, MO444183C2.psi, -1, contDiff_const, MO444183C2.contDiff_psi,
    tendsto_const_nhds, tendsto_const_nhds, ?_, by norm_num, ?_, ?_,
    MO444183C2.not_integrable_sq⟩
  · intro x
    simp [MO444183C2.deriv_psi]
  · intro x
    simp [MO444183C2.psi, (Real.exp_pos x).ne']
  · have : (fun x : ℝ => ‖MO444183C2.psi x‖) = Real.exp := funext MO444183C2.norm_psi
    rw [this]
    exact Real.tendsto_exp_atTop
