import OMAStatements.S_mo_215575_c2
import Mathlib

namespace MO215575Aux

open OMA.S_mo_215575_c2

lemma fderiv_holo (ψ : ℂ → ℂ) (w : ℂ) (hψ : DifferentiableAt ℂ ψ w) (v : ℂ) :
    fderiv ℝ ψ w v = v * deriv ψ w := by
  have h := (hψ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h]
  simp [smul_eq_mul]

lemma fderiv_comp_apply (f ψ : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℝ f z)
    (hψ : DifferentiableAt ℂ ψ (f z)) (v : ℂ) :
    fderiv ℝ (ψ ∘ f) z v = fderiv ℝ f z v * deriv ψ (f z) := by
  rw [fderiv_comp z (hψ.restrictScalars ℝ) hf, ContinuousLinearMap.comp_apply,
    fderiv_holo ψ (f z) hψ]

end MO215575Aux

open OMA.S_mo_215575_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_215575_c2.main := by
  refine ⟨fun f ψ z hf hψ => ?_, fun f z hf => ?_⟩
  · have h1 : fz (ψ ∘ f) z = deriv ψ (f z) * fz f z := by
      unfold fz
      rw [MO215575Aux.fderiv_comp_apply f ψ z hf hψ, MO215575Aux.fderiv_comp_apply f ψ z hf hψ]
      ring
    have h2 : fbarz (ψ ∘ f) z = deriv ψ (f z) * fbarz f z := by
      unfold fbarz
      rw [MO215575Aux.fderiv_comp_apply f ψ z hf hψ, MO215575Aux.fderiv_comp_apply f ψ z hf hψ]
      ring
    refine ⟨h1, h2, fun hne => ?_⟩
    unfold beltrami
    rw [h1, h2, mul_div_mul_left _ _ hne]
  · unfold beltrami fbarz
    rw [MO215575Aux.fderiv_holo f z hf, MO215575Aux.fderiv_holo f z hf]
    have : Complex.I * (Complex.I * deriv f z) = - deriv f z := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [this]; simp
