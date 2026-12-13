import OMAStatements.S_mo_478668
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_478668

theorem x213w8_Q (k v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun v : ℝ => ((v ^ (k / 2) : ℝ) : ℂ)) (((k / 2 * v ^ (k / 2 - 1) : ℝ)) : ℂ) v :=
  (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).ofReal_comp

theorem x213w8_P (k v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun v : ℝ => ((k / 2 * v ^ (k / 2 - 1) : ℝ) : ℂ))
      (((k / 2 * ((k / 2 - 1) * v ^ (k / 2 - 1 - 1)) : ℝ)) : ℂ) v :=
  ((Real.hasDerivAt_rpow_const (p := k / 2 - 1) (Or.inl hv.ne')).const_mul (k / 2)).ofReal_comp

theorem x213w8_px (k : ℝ) (f : ℝ → ℝ → ℂ) (u v : ℝ) :
    partialX (fun u v => ((v ^ (k / 2) : ℝ) : ℂ) * f u v) u v =
      ((v ^ (k / 2) : ℝ) : ℂ) * partialX f u v := by
  unfold partialX
  exact deriv_const_mul_field _

theorem x213w8_pxx (k : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    partialX (partialX (fun u v => ((v ^ (k / 2) : ℝ) : ℂ) * f u v)) x y =
      ((y ^ (k / 2) : ℝ) : ℂ) * partialX (partialX f) x y := by
  have : (fun u => partialX (fun u v => ((v ^ (k / 2) : ℝ) : ℂ) * f u v) u y) =
      fun u => ((y ^ (k / 2) : ℝ) : ℂ) * partialX f u y := by
    funext u; exact x213w8_px k f u y
  change deriv (fun u => partialX (fun u v => ((v ^ (k / 2) : ℝ) : ℂ) * f u v) u y) x = _
  rw [this]
  exact deriv_const_mul_field _

theorem x213w8_pyy (k : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) (hy : 0 < y)
    (hF : ∀ᶠ v in nhds y, DifferentiableAt ℝ (fun t : ℝ => f x t) v)
    (hFy : DifferentiableAt ℝ (fun v : ℝ => partialY f x v) y) :
    partialY (partialY (fun u v => ((v ^ (k / 2) : ℝ) : ℂ) * f u v)) x y =
      (((k / 2 * ((k / 2 - 1) * y ^ (k / 2 - 1 - 1)) : ℝ)) : ℂ) * f x y +
        (((k / 2 * y ^ (k / 2 - 1) : ℝ)) : ℂ) * partialY f x y +
        ((((k / 2 * y ^ (k / 2 - 1) : ℝ)) : ℂ) * partialY f x y +
          ((y ^ (k / 2) : ℝ) : ℂ) * partialY (partialY f) x y) := by
  have hev : (fun v => partialY (fun u v => ((v ^ (k / 2) : ℝ) : ℂ) * f u v) x v) =ᶠ[nhds y]
      fun v => (((k / 2 * v ^ (k / 2 - 1) : ℝ)) : ℂ) * f x v +
        ((v ^ (k / 2) : ℝ) : ℂ) * partialY f x v := by
    filter_upwards [hF, lt_mem_nhds hy] with v hv hvpos
    have h := (x213w8_Q k v hvpos).mul hv.hasDerivAt
    exact h.deriv
  change deriv (fun v => partialY (fun u v => ((v ^ (k / 2) : ℝ) : ℂ) * f u v) x v) y = _
  rw [hev.deriv_eq]
  have h1 := (x213w8_P k y hy).mul (hF.self_of_nhds.hasDerivAt)
  have h2 := (x213w8_Q k y hy).mul hFy.hasDerivAt
  exact (h1.add h2).deriv

theorem OMA.solution : type_of% @OMA.S_mo_478668.main := by
  intro k f x y hy hF hFy g
  have hX := x213w8_px k f x y
  have hXX := x213w8_pxx k f x y
  have hYY := x213w8_pyy k f x y hy hF hFy
  have hmain : maassLaplacian k g x y =
      ((y ^ (k / 2) : ℝ) : ℂ) *
        (hypLaplacian k f x y + ((k / 2 * (1 - k / 2) : ℝ) : ℂ) * f x y) := by
    unfold maassLaplacian hypLaplacian
    simp only [g]
    rw [hX, hXX, hYY]
    have e1 : y ^ (k / 2 - 1) = y ^ (k / 2) / y := Real.rpow_sub_one hy.ne' _
    have e2 : y ^ (k / 2 - 1 - 1) = y ^ (k / 2) / y / y := by
      rw [Real.rpow_sub_one hy.ne', e1]
    rw [e1, e2]
    have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨hmain, fun h1 h2 => ?_⟩
  have hhyp : hypLaplacian k f x y = 0 := by
    unfold hypLaplacian
    rw [h1, h2]
    ring
  refine ⟨hhyp, ?_⟩
  rw [hmain, hhyp]
  simp only [g]
  ring
