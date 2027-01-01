import OMAStatements.S_wp_hilbert_polya_conjecture_c2
import Mathlib

namespace V4_hilbertpolya

theorem im_eq (ρ : ℂ) : (-Complex.I * (ρ - 1 / 2)).im = -(ρ.re - 1 / 2) := by
  simp [Complex.mul_im]

end V4_hilbertpolya

theorem OMA.solution : type_of% @OMA.S_wp_hilbert_polya_conjecture_c2.main := by
  intro E _ _ T hT h ρ hρ
  have hc := hT.conj_eigenvalue_eq_self (h ρ hρ)
  have him : (-Complex.I * (ρ - 1 / 2)).im = 0 := Complex.conj_eq_iff_im.mp hc
  rw [V4_hilbertpolya.im_eq] at him
  linarith
