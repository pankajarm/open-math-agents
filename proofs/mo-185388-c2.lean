import OMAStatements.S_mo_185388_c2
import Mathlib

namespace P185388
open Complex Filter Topology OMA.S_mo_185388_c2

variable (w : ℝ → ℝ)

/-- The logarithm `L(y) = log (w(y)/2π)`, larger than `1`. -/
lemma L_gt (t : ℝ) (ht : 2 * Real.pi * Real.exp 1 < t) : 1 < Real.log (t / (2 * Real.pi)) := by
  have h0 : 0 < t := lt_trans (by positivity) ht
  rw [Real.lt_log_iff_exp_lt (div_pos h0 Real.two_pi_pos), lt_div_iff₀ Real.two_pi_pos]
  linarith

lemma deriv_w (hw : ∀ y : ℝ, 11 / 8 < y → DifferentiableAt ℝ w y ∧ 2 * Real.pi * Real.exp 1 < w y ∧
        w y / (2 * Real.pi) * Real.log (w y / (2 * Real.pi * Real.exp 1)) = y - 11 / 8)
    (y : ℝ) (hy : 11 / 8 < y) :
    deriv w y = 2 * Real.pi / Real.log (w y / (2 * Real.pi)) := by
  obtain ⟨hd, hw0, -⟩ := hw y hy
  have hpos : 0 < w y := lt_trans (by positivity) hw0
  have hc : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  have h1 : HasDerivAt (fun z => w z / (2 * Real.pi) * Real.log (w z / (2 * Real.pi * Real.exp 1)))
      (deriv w y / (2 * Real.pi) * Real.log (w y / (2 * Real.pi * Real.exp 1)) +
        w y / (2 * Real.pi) * ((deriv w y / (2 * Real.pi * Real.exp 1)) / (w y / (2 * Real.pi * Real.exp 1))))
      y := by
    have h2 := hd.hasDerivAt
    exact (h2.div_const _).mul ((h2.div_const _).log (div_pos hpos hc).ne')
  have h3 : HasDerivAt (fun z => w z / (2 * Real.pi) * Real.log (w z / (2 * Real.pi * Real.exp 1))) 1 y := by
    refine ((hasDerivAt_id y).sub_const (11 / 8 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with z hz
    exact (hw z hz).2.2
  have h4 := h1.unique h3
  have h5 : Real.log (w y / (2 * Real.pi * Real.exp 1)) = Real.log (w y / (2 * Real.pi)) - 1 := by
    rw [div_mul_eq_div_div, Real.log_div (by positivity) (by positivity), Real.log_exp]
  rw [h5] at h4
  have hL := L_gt (w y) hw0
  have hwne : w y ≠ 0 := hpos.ne'
  rw [eq_div_iff (by linarith)]
  field_simp at h4
  linarith

lemma hasDeriv_s (y : ℝ) (hd : DifferentiableAt ℝ w y) :
    HasDerivAt (s w) (I * ((deriv w y : ℝ) : ℂ)) y := by
  have := (hd.hasDerivAt.ofReal_comp).const_mul I
  exact this.const_add (1 / 2 : ℂ)

lemma s_ne (y : ℝ) : s w y ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp [s] at this

lemma zeta_diff {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ (deriv riemannZeta) z := by
  have h := (differentiableOn_riemannZeta.deriv isOpen_compl_singleton) z hz
  exact h.differentiableAt (isOpen_compl_singleton.mem_nhds hz)

lemma hasDeriv_f (y : ℝ) (hd : DifferentiableAt ℝ w y) :
    HasDerivAt (f w) (deriv riemannZeta (s w y) * (I * ((deriv w y : ℝ) : ℂ))) y :=
  (differentiableAt_riemannZeta (s_ne w y)).hasDerivAt.comp y (hasDeriv_s w y hd)

lemma key (p N R c : ℝ) (hp : 0 < p) (hN : 0 < N) (hc : 0 < c) :
    p * √N = c / (p ^ 3 * |R| / (p * √N) ^ 3) ↔ |R| / N = c / p := by
  have hM : 0 < √N := Real.sqrt_pos.2 hN
  have hsq : √N ^ 2 = N := Real.sq_sqrt hN.le
  have hsplit : |R| / N = |R| / √N ^ 2 := by rw [hsq]
  rw [hsplit]
  set M := √N
  have e : p ^ 3 * |R| / (p * M) ^ 3 = |R| / M ^ 3 := by field_simp
  rw [e]
  by_cases hR : R = 0
  · rw [hR]
    simp only [abs_zero, zero_div, div_zero]
    constructor
    · intro h; exfalso; have := mul_pos hp hM; linarith
    · intro h; exfalso; have : 0 < c / p := div_pos hc hp
      linarith
  · have hRp : 0 < |R| := abs_pos.2 hR
    rw [div_div_eq_mul_div, eq_div_iff hRp.ne', div_eq_div_iff (by positivity) hp.ne']
    constructor
    · intro h
      apply mul_left_cancel₀ hM.ne'
      linear_combination h
    · intro h
      linear_combination M * h

end P185388

open Complex Filter Topology OMA.S_mo_185388_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_185388_c2.main := by
  intro w hw y hy
  have hdw := P185388.deriv_w w hw y hy
  refine ⟨hdw, fun ha => ?_⟩
  obtain ⟨hd, hw0, -⟩ := hw y hy
  have hpos : 0 < w y := lt_trans (by positivity) hw0
  have hL := P185388.L_gt (w y) hw0
  set L := Real.log (w y / (2 * Real.pi)) with hLdef
  -- the derivative of `w` near `y`
  have hev : deriv w =ᶠ[𝓝 y] fun z => 2 * Real.pi / Real.log (w z / (2 * Real.pi)) := by
    filter_upwards [lt_mem_nhds hy] with z hz
    exact P185388.deriv_w w hw z hz
  have hw2 : DifferentiableAt ℝ (deriv w) y := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine (differentiableAt_const _).div ((hd.div_const _).log (div_pos hpos (by positivity)).ne') (by linarith)
  set p := deriv w y with hp
  set q := deriv (deriv w) y with hq
  set a := deriv riemannZeta (s w y) with haa
  set b := deriv (deriv riemannZeta) (s w y) with hb
  have hf1 : deriv (f w) y = a * (I * (p : ℂ)) := (P185388.hasDeriv_f w y hd).deriv
  have hevf : deriv (f w) =ᶠ[𝓝 y] fun z => deriv riemannZeta (s w z) * (I * ((deriv w z : ℝ) : ℂ)) := by
    filter_upwards [lt_mem_nhds hy] with z hz
    exact (P185388.hasDeriv_f w z (hw z hz).1).deriv
  have hf2 : deriv (deriv (f w)) y = b * (I * (p : ℂ)) * (I * (p : ℂ)) + a * (I * (q : ℂ)) := by
    rw [hevf.deriv_eq]
    have h1 := ((P185388.zeta_diff (P185388.s_ne w y)).hasDerivAt.comp y
      (P185388.hasDeriv_s w y hd))
    have h2 := (hw2.hasDerivAt.ofReal_comp).const_mul I
    exact (h1.mul h2).deriv
  have hpp : 0 < p := by rw [hdw]; exact div_pos Real.two_pi_pos (by linarith)
  unfold v κ
  rw [hf1, hf2]
  have hN : 0 < a.re ^ 2 + a.im ^ 2 := by
    rcases eq_or_ne a.re 0 with h | h
    · have : a.im ≠ 0 := fun h' => ha (Complex.ext h h')
      positivity
    · positivity
  have hnorm : ‖a * (I * (p : ℂ))‖ = p * √(a.re ^ 2 + a.im ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hpp.le, one_mul,
      Complex.norm_def, Complex.normSq_apply]
    ring_nf
  rw [hnorm]
  have hre : (a * (I * (p : ℂ))).re = -p * a.im := by simp <;> ring
  have him : (a * (I * (p : ℂ))).im = p * a.re := by simp <;> ring
  have hre2 : (b * (I * (p : ℂ)) * (I * (p : ℂ)) + a * (I * (q : ℂ))).re = -p ^ 2 * b.re - q * a.im := by
    simp; ring
  have him2 : (b * (I * (p : ℂ)) * (I * (p : ℂ)) + a * (I * (q : ℂ))).im = -p ^ 2 * b.im + q * a.re := by
    simp; ring
  rw [hre, him, hre2, him2]
  have hdiv : (b / a).re = (b.re * a.re + b.im * a.im) / (a.re ^ 2 + a.im ^ 2) := by
    rw [Complex.div_re, Complex.normSq_apply]
    field_simp
  rw [hdiv]
  set R := b.re * a.re + b.im * a.im with hR
  set N := a.re ^ 2 + a.im ^ 2 with hNdef
  have hcross : -p * a.im * (-p ^ 2 * b.im + q * a.re) - p * a.re * (-p ^ 2 * b.re - q * a.im) =
      p ^ 3 * R := by rw [hR]; ring
  rw [hcross]
  rw [abs_mul, abs_of_pos (pow_pos hpp 3), abs_div, abs_of_pos hN]
  have hL' : L = 2 * Real.pi / p := by rw [hdw]; field_simp
  rw [hL']
  exact P185388.key p N R _ hpp hN Real.two_pi_pos
