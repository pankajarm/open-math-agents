import OMAStatements.S_arxiv_2406_06733_c2
import Mathlib

namespace W03Torus

open Complex

theorem cayley_eq (c τ : ℂ) (hc : c ≠ 0) :
    OMA.S_arxiv_2406_06733_c2.cayley τ = (c * τ - I * c) / (c * τ + I * c) := by
  unfold OMA.S_arxiv_2406_06733_c2.cayley
  rw [show c * τ - I * c = c * (τ - I) by ring, show c * τ + I * c = c * (τ + I) by ring,
    mul_div_mul_left _ _ hc]

theorem normle (z : ℂ) (M : ℝ) (h1 : |z.re| ≤ M) (h2 : |z.im| ≤ M) : ‖z‖ ≤ 2 * M := by
  have := Complex.norm_le_abs_re_add_abs_im z
  linarith

theorem key (M R t β γ : ℝ) (hM : 0 ≤ M) (hR4 : 4 * M ≤ R) (hR : 0 < R)
    (hγ : |γ| ≤ M) (hβ : |β| ≤ M) :
    ‖((⟨R * Real.sin t, β⟩ : ℂ) - I * ⟨R * Real.cos t, γ⟩) /
        ((⟨R * Real.sin t, β⟩ : ℂ) + I * ⟨R * Real.cos t, γ⟩) + exp (2 * t * I)‖
      ≤ 8 * M / R := by
  set e : ℂ := exp (2 * t * I) with he
  have hre : e.re = Real.cos (2 * t) := by
    rw [he, show (2 * t * I : ℂ) = ((2 * t : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]
  have him : e.im = Real.sin (2 * t) := by
    rw [he, show (2 * t * I : ℂ) = ((2 * t : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im]
  have hen : ‖e‖ = 1 := by
    rw [he, show (2 * t * I : ℂ) = ((2 * t : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  set u : ℂ := ⟨R * Real.sin t, β⟩
  set c : ℂ := ⟨R * Real.cos t, γ⟩
  set w : ℂ := ⟨γ, β⟩
  set w' : ℂ := ⟨-γ, β⟩
  set D : ℂ := u + I * c
  have hc2 : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := by
    rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq t]; ring
  have hs2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
  have hpy := Real.sin_sq_add_cos_sq t
  have hnum : (u - I * c) + e * D = w + e * w' := by
    apply Complex.ext
    · simp only [u, c, D, w, w', add_re, sub_re, mul_re, I_re, I_im, add_im, mul_im, hre, him]
      rw [hc2, hs2]
      linear_combination (-(R * Real.sin t)) * hpy
    · simp only [u, c, D, w, w', add_im, sub_im, mul_re, mul_im, I_re, I_im, add_re, hre, him]
      rw [hc2, hs2]
      linear_combination (R * Real.cos t) * hpy
  have hDw : D - w' = ⟨R * Real.sin t, R * Real.cos t⟩ := by
    apply Complex.ext <;> simp [D, u, c, w'] <;> ring
  have hDn : ‖D - w'‖ = R := by
    rw [hDw, Complex.norm_def, Complex.normSq_mk]
    rw [show R * Real.sin t * (R * Real.sin t) + R * Real.cos t * (R * Real.cos t)
      = R ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) by ring, hpy, mul_one,
      Real.sqrt_sq hR.le]
  have hw : ‖w‖ ≤ 2 * M := normle w M (by simpa [w] using hγ) (by simpa [w] using hβ)
  have hw' : ‖w'‖ ≤ 2 * M := normle w' M (by simpa [w'] using hγ) (by simpa [w'] using hβ)
  have hD : R / 2 ≤ ‖D‖ := by
    have := norm_sub_le D w'
    rw [hDn] at this
    linarith
  have hDpos : 0 < ‖D‖ := by linarith
  have hD0 : D ≠ 0 := norm_pos_iff.mp hDpos
  have hsum : (u - I * c) / D + e = (w + e * w') / D := by
    rw [← hnum]; field_simp
  rw [hsum, norm_div]
  have hN : ‖w + e * w'‖ ≤ 4 * M := by
    calc ‖w + e * w'‖ ≤ ‖w‖ + ‖e * w'‖ := norm_add_le _ _
      _ = ‖w‖ + ‖w'‖ := by rw [norm_mul, hen, one_mul]
      _ ≤ 4 * M := by linarith
  rw [div_le_div_iff₀ hDpos hR]
  nlinarith [norm_nonneg (w + e * w')]

end W03Torus

open Complex in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06733_c2.main := by
  intro M R t c τ hM hR4 hR hc hre hre2 him him2
  rw [W03Torus.cayley_eq c τ hc]
  have e1 : c * τ = ⟨R * Real.sin t, (c * τ).im⟩ := Complex.ext (by simpa using hre2) rfl
  have e2 : c = ⟨R * Real.cos t, c.im⟩ := Complex.ext (by simpa using hre) rfl
  generalize hb : (c * τ).im = β at e1 him2
  generalize hg : c.im = γ at e2 him
  rw [e1, e2]
  exact W03Torus.key M R t β γ hM hR4 hR him him2
