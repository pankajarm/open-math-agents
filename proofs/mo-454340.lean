import OMAStatements.S_mo_454340
import Mathlib

namespace OMA.W2694

open UpperHalfPlane

theorem key (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (M : ℝ)
    (hM : ∀ z : UpperHalfPlane, dist (g • z) z ≤ M) (z : UpperHalfPlane) :
    Complex.normSq ((g 1 0 : ℂ) * (z : ℂ) ^ 2 + ((g 1 1 : ℂ) - g 0 0) * (z : ℂ) - g 0 1)
      ≤ 2 * (Real.cosh M - 1) * z.im ^ 2 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hy : 0 < z.im := z.im_pos
  have hcosh : Real.cosh (dist (g • z) z) ≤ Real.cosh M := by
    rw [Real.cosh_le_cosh]
    have h0 := dist_nonneg (x := g • z) (y := z)
    have h1 := hM z
    rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
    exact h1
  rw [UpperHalfPlane.cosh_dist] at hcosh
  have hw : ((g • z : UpperHalfPlane) : ℂ) =
      ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
    simpa using coe_specialLinearGroup_apply g z
  have hD : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    rcases him with h1 | h1
    · rw [h1] at hre hdet
      simp at hre
      rw [hre] at hdet
      simp at hdet
    · linarith
  have hnD : 0 < Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) := Complex.normSq_pos.mpr hD
  have hdist : dist ((g • z : UpperHalfPlane) : ℂ) (z : ℂ) ^ 2 =
      Complex.normSq ((g 1 0 : ℂ) * (z : ℂ) ^ 2 + ((g 1 1 : ℂ) - g 0 0) * (z : ℂ) - g 0 1) /
        Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) := by
    rw [Complex.dist_eq, hw, Complex.sq_norm]
    have : ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) - z =
        -(((g 1 0 : ℂ) * (z : ℂ) ^ 2 + ((g 1 1 : ℂ) - g 0 0) * (z : ℂ) - g 0 1) /
          ((g 1 0 : ℂ) * z + g 1 1)) := by
      have hD' : (z : ℂ) * (g 1 0 : ℂ) + g 1 1 ≠ 0 := by rw [mul_comm]; exact hD
      field_simp
      ring
    rw [this, Complex.normSq_neg, Complex.normSq_div]
  have him : (g • z).im = z.im / Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) := by
    rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq]
    simp [UpperHalfPlane.denom]
  rw [hdist, him] at hcosh
  set nP := Complex.normSq ((g 1 0 : ℂ) * (z : ℂ) ^ 2 + ((g 1 1 : ℂ) - g 0 0) * (z : ℂ) - g 0 1)
  set nD := Complex.normSq ((g 1 0 : ℂ) * z + g 1 1)
  have : nP / nD / (2 * (z.im / nD) * z.im) = nP / (2 * z.im ^ 2) := by
    field_simp
  rw [this] at hcosh
  have h2 : nP / (2 * z.im ^ 2) ≤ Real.cosh M - 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

theorem lim0 (G : ℝ → ℝ) (hG : Continuous G) (h : ∀ t : ℝ, 0 < t → G t ≤ 0) : G 0 ≤ 0 := by
  have ht : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0)) :=
    hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht => h t ht)

theorem mainthm (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hb : ∃ M : ℝ, ∀ z : UpperHalfPlane, dist (g • z) z ≤ M) (z : UpperHalfPlane) : g • z = z := by
  obtain ⟨M, hM⟩ := hb
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  set K := 2 * (Real.cosh M - 1) with hK
  have hk := key g M hM
  -- points i t
  have hb0 : g 0 1 = 0 := by
    have := lim0 (fun t => (g 1 0 * t ^ 2 + g 0 1) ^ 2 - K * t ^ 2) (by fun_prop) (by
      intro t ht
      have h := hk (UpperHalfPlane.mk (t * Complex.I) (by simpa using ht))
      simp [Complex.normSq_apply, pow_two] at h
      nlinarith [sq_nonneg ((g 1 1 - g 0 0) * t)])
    simp at this
    nlinarith [sq_nonneg (g 0 1)]
  have hc0 : g 1 0 = 0 := by
    have := lim0 (fun t => (g 1 0) ^ 2 + (g 1 1 - g 0 0) ^ 2 * t ^ 2 - K * t ^ 2) (by fun_prop) (by
      intro t ht
      have h := hk (UpperHalfPlane.mk (t⁻¹ * Complex.I) (by simpa using ht))
      simp [Complex.normSq_apply, pow_two, hb0] at h
      have e : (g 1 0) ^ 2 + (g 1 1 - g 0 0) ^ 2 * t ^ 2 - K * t ^ 2 =
          (g 1 0 * (t⁻¹ * t⁻¹) * (g 1 0 * (t⁻¹ * t⁻¹)) + (g 1 1 - g 0 0) * t⁻¹ * ((g 1 1 - g 0 0) * t⁻¹)
            - 2 * (Real.cosh M - 1) * (t⁻¹ * t⁻¹)) * t ^ 4 := by
        rw [hK]; field_simp
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    simp at this
    nlinarith [sq_nonneg (g 1 0)]
  have had : g 0 0 = g 1 1 := by
    have := lim0 (fun t => (g 1 1 - g 0 0) ^ 2 * (1 + t ^ 2) - K * t ^ 2) (by fun_prop) (by
      intro t ht
      have h := hk (UpperHalfPlane.mk (t⁻¹ + Complex.I) (by simp))
      simp [Complex.normSq_apply, pow_two, hb0, hc0] at h
      have e : (g 1 1 - g 0 0) ^ 2 * (1 + t ^ 2) - K * t ^ 2 =
          ((g 1 1 - g 0 0) * t⁻¹ * ((g 1 1 - g 0 0) * t⁻¹) + (g 1 1 - g 0 0) * (g 1 1 - g 0 0)
            - 2 * (Real.cosh M - 1)) * t ^ 2 := by
        rw [hK]; field_simp
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    simp at this
    nlinarith [sq_nonneg (g 1 1 - g 0 0)]
  have ha : g 1 1 ≠ 0 := by
    intro h; rw [h, hb0] at hdet; simp at hdet
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp [hb0, hc0, had]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast ha)

end OMA.W2694

theorem OMA.solution : type_of% @OMA.S_mo_454340.main := OMA.W2694.mainthm
