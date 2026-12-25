import OMAStatements.S_mo_503368
import Mathlib

namespace OMA_H_S

open OMA.S_mo_503368

lemma fy (x t : ℝ) : HasDerivAt (fun u => hypPot x u) (t / x) t := by
  have := (((hasDerivAt_id t).pow 2).div_const (2*x)).const_add (-Real.log x)
  refine this.congr_deriv ?_
  simp
  ring

lemma fx (s y : ℝ) (h : s ≠ 0) : HasDerivAt (fun t => hypPot t y) (-s⁻¹ - y^2/(2*s^2)) s := by
  have := ((Real.hasDerivAt_log h).neg).add ((hasDerivAt_const s (y^2)).div ((hasDerivAt_id s).const_mul 2) (by simpa using h))
  refine this.congr_deriv ?_
  simp
  field_simp
  ring

lemma dy (x : ℝ) : (fun t => deriv (fun u => hypPot x u) t) = fun t => t / x :=
  funext fun t => (fy x t).deriv

lemma xx (x y : ℝ) (h : 0 < x) : deriv (fun s => deriv (fun t => hypPot t y) s) x = 1 / x ^ 2 + y ^ 2 / x ^ 3 := by
  have e : (fun s => deriv (fun t => hypPot t y) s) =ᶠ[nhds x] fun s => -s⁻¹ - y^2/(2*s^2) := by
    filter_upwards [eventually_ne_nhds h.ne'] with s hs
    exact (fx s y hs).deriv
  rw [e.deriv_eq]
  have := ((hasDerivAt_inv h.ne').neg).sub ((hasDerivAt_const x (y^2)).div (((hasDerivAt_id x).pow 2).const_mul 2) (by simpa using h.ne'))
  refine (this.congr_deriv ?_).deriv
  simp
  field_simp
  ring

lemma divx (c x : ℝ) (h : x ≠ 0) : HasDerivAt (fun s => c / s) (-c / x^2) x := by
  have := (hasDerivAt_const x c).div (hasDerivAt_id x) h
  refine this.congr_deriv ?_
  simp

lemma xy (x y : ℝ) (h : 0 < x) : deriv (fun s => deriv (fun t => hypPot s t) y) x = -y / x ^ 2 := by
  have e : (fun s => deriv (fun t => hypPot s t) y) = fun s => y / s :=
    funext fun s => (fy s y).deriv
  rw [e]
  exact (divx y x h.ne').deriv

lemma yy (x y : ℝ) : deriv (fun s => deriv (fun t => hypPot x t) s) y = 1 / x := by
  rw [dy]
  exact ((hasDerivAt_id y).div_const x).deriv

end OMA_H_S

open OMA_H_S OMA.S_mo_503368 in
theorem OMA.solution : type_of% @OMA.S_mo_503368.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n g dYZ dZY Y Z nY nZ nsY nsZ hs h1 h2 h3
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    linarith [hs nsY Z, hs nZ Y]
  · intro x y h
    simp only [xx x y h, xy x y h, yy x y]
    have e : (1 / x ^ 2 + y ^ 2 / x ^ 3) * (1 / x) - (-y / x ^ 2) ^ 2 = 1 / x ^ 3 := by
      field_simp
      ring
    refine ⟨trivial, trivial, trivial, by positivity, by positivity, e, ?_⟩
    rw [e]; positivity
  · intro x y h
    have a : (fun s => deriv (fun t => deriv (fun u => hypPot s u) t) y) = fun s => 1 / s :=
      funext fun s => yy s y
    have b : (fun s => deriv (fun t => deriv (fun u => hypPot t u) s) x) = fun s => -s / x^2 :=
      funext fun s => xy x s h
    rw [a, b, (divx 1 x h.ne').deriv]
    exact (((hasDerivAt_id y).neg).div_const (x^2)).deriv.symm
  · intro f df ddf g x0 y0 hf _ _ hg hr h0
    have hy : df x0 = y0 := by rw [← h0]; exact hr y0
    rw [← h0] at hf
    have := (hg.mul (hasDerivAt_id y0)).sub (hf.comp y0 hg)
    refine this.congr_deriv ?_
    rw [h0, hy]
    simp
    ring
