import OMAStatements.S_mo_441587
import Mathlib
-- Credit: @pankajarm (uses Mathlib's Real.fourier_mul_convolution_eq)

open MeasureTheory FourierTransform

namespace OMA.X200w3A

theorem fourier_eq (f : ℝ → ℂ) (ξ : ℝ) :
    OMA.S_mo_441587.fourier f ξ = 𝓕 f (-ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, OMA.S_mo_441587.fourier]
  congr 1
  funext x
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

theorem conv_eq (f g : ℝ → ℂ) :
    OMA.S_mo_441587.conv f g = convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext x
  rw [convolution_def, OMA.S_mo_441587.conv]
  rfl

end OMA.X200w3A

theorem OMA.solution : type_of% @OMA.S_mo_441587.main := by
  intro f g hf hg ξ
  rw [OMA.X200w3A.fourier_eq, OMA.X200w3A.fourier_eq, OMA.X200w3A.fourier_eq,
    OMA.X200w3A.conv_eq]
  exact Real.fourier_mul_convolution_eq hf hg (-ξ)
