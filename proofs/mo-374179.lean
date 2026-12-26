import OMAStatements.S_mo_374179
import Mathlib

namespace OMA_H_S
open Real MeasureTheory Set OMA.S_mo_374179

noncomputable def U (t x : ℝ) : ℝ := sinh (1 - exp (-t)) * sin x

theorem hE (r : ℝ) : HasDerivAt (fun r : ℝ => exp (-r)) (-exp (-r)) r := by
  have := (hasDerivAt_neg r).exp
  simpa using this

theorem d0 (x r : ℝ) : deriv (fun r => U r x) r = cosh (1 - exp (-r)) * exp (-r) * sin x := by
  have h := (((hE r).const_sub 1).sinh).mul_const (sin x)
  have : HasDerivAt (fun r => U r x) (cosh (1 - exp (-r)) * exp (-r) * sin x) r := by
    exact h.congr_deriv (by ring)
  exact this.deriv

theorem d2 (x t : ℝ) : deriv (fun s => deriv (fun r => U r x) s) t =
    (sinh (1 - exp (-t)) * exp (-t) ^ 2 - cosh (1 - exp (-t)) * exp (-t)) * sin x := by
  have e : (fun r => deriv (fun r => U r x) r) = fun r => cosh (1 - exp (-r)) * exp (-r) * sin x := funext (d0 x)
  rw [e]
  have h := ((((hE t).const_sub 1).cosh).mul (hE t)).mul_const (sin x)
  have : HasDerivAt (fun r => cosh (1 - exp (-r)) * exp (-r) * sin x)
      ((sinh (1 - exp (-t)) * exp (-t) ^ 2 - cosh (1 - exp (-t)) * exp (-t)) * sin x) t := by
    exact h.congr_deriv (by ring)
  exact this.deriv

theorem d3 (t z : ℝ) : deriv (fun z => deriv (U t) z) z = - (sinh (1 - exp (-t)) * sin z) := by
  have e : (fun z => deriv (U t) z) = fun z => sinh (1 - exp (-t)) * cos z := by
    funext z
    have : HasDerivAt (U t) (sinh (1 - exp (-t)) * cos z) z := by
      unfold U; exact (hasDerivAt_sin z).const_mul _
    exact this.deriv
  rw [e]
  have : HasDerivAt (fun z => sinh (1 - exp (-t)) * cos z) (sinh (1 - exp (-t)) * (-sin z)) z :=
    (hasDerivAt_cos z).const_mul _
  rw [this.deriv]; ring


theorem bnd (t : ℝ) (ht : 0 < t) : sinh (1 - exp (-t)) ^ 2 ≤ sinh 1 ^ 2 := by
  have h1 : exp (-t) < 1 := by have := Real.exp_lt_exp.mpr (show -t < 0 by linarith); simpa using this
  have h0 : 0 < exp (-t) := exp_pos _
  have a : 0 ≤ sinh (1 - exp (-t)) := Real.sinh_nonneg_iff.mpr (by linarith)
  have b : sinh (1 - exp (-t)) ≤ sinh 1 := Real.sinh_le_sinh.mpr (by linarith)
  nlinarith

end OMA_H_S

open Real MeasureTheory Set OMA.S_mo_374179 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_374179.main := by
  refine ⟨fun t ht => ?_, U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold density
    refine ⟨by positivity, ?_⟩
    have : exp (-t) ≤ 1 := by rw [exp_le_one_iff]; linarith
    have h0 : 0 ≤ exp (-t) := (exp_pos _).le
    nlinarith
  · unfold U
    exact (Real.contDiff_sinh.comp (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_fst.neg)))).mul
      (Real.contDiff_sin.comp contDiff_snd)
  · intro p _
    unfold laplace density
    rw [d0, d2, d3]
    have : exp (-p.1) ≠ 0 := (exp_pos _).ne'
    field_simp
    ring
  · intro t; simp [U]
  · intro x; simp [U]
  · have : exp (-1) < 1 := by have := Real.exp_lt_exp.mpr (show (-1:ℝ) < 0 by norm_num); simpa using this
    simp only [U, sin_pi_div_two, mul_one]
    intro h
    rw [Real.sinh_eq_zero] at h
    linarith
  · have h1 : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 π) := integrableOn_const (by simp)
    have hg : IntegrableOn (fun p : ℝ × ℝ => sinh 1 ^ 2 * (exp (-p.1) * 1)) strip := by
      unfold strip IntegrableOn
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (Integrable.mul_prod h1 h2).const_mul _
    have hc : Continuous (fun p : ℝ × ℝ => U p.1 p.2 ^ 2 * density p.1) := by
      unfold U density
      fun_prop
    refine Integrable.mono' hg hc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr (Filter.Eventually.of_forall ?_)
    intro p hp
    have ht : 0 < p.1 := hp.1
    have hs : sin p.2 ^ 2 ≤ 1 := sin_sq_le_one _
    have hb := bnd p.1 ht
    have h0 : 0 < exp (-p.1) := exp_pos _
    rw [Real.norm_eq_abs]
    unfold U density
    rw [abs_of_nonneg (by positivity), mul_pow]
    have : sinh (1 - exp (-p.1)) ^ 2 * sin p.2 ^ 2 ≤ sinh 1 ^ 2 * 1 :=
      mul_le_mul hb hs (by positivity) (by positivity)
    nlinarith
