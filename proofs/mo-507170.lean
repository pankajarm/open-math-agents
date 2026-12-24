import OMAStatements.S_mo_507170
import Mathlib

namespace OMA_H_S

lemma K_ge (k : ℝ) (hk : k^2 < 1) : Real.pi/2 ≤ OMA.S_mo_507170.ellipticK k := by
  unfold OMA.S_mo_507170.ellipticK
  have hpos : ∀ θ : ℝ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
    intro θ
    have h1 := Real.sin_sq_le_one θ
    nlinarith [sq_nonneg k, sq_nonneg (Real.sin θ)]
  have hc : Continuous (fun θ : ℝ => (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) := by
    apply Continuous.inv₀
    · fun_prop
    · intro θ
      exact (Real.sqrt_pos.2 (hpos θ)).ne'
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := Real.pi/2)
    (f := fun _ => (1:ℝ)) (g := fun θ : ℝ => (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹)
    (by positivity) (by simp) (hc.intervalIntegrable _ _) (by
      intro θ _
      apply (one_le_inv₀ (Real.sqrt_pos.2 (hpos θ))).2
      rw [Real.sqrt_le_one]
      nlinarith [sq_nonneg (k * Real.sin θ)])
  simpa using h

lemma G_le : Real.Gamma ((1:ℝ)/24) ≤ 24 := by
  have h := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num)
    (show (2:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num)
    (show (0:ℝ) ≤ 23/24 by norm_num) (show (0:ℝ) ≤ 1/24 by norm_num)
    (show (23/24:ℝ) + 1/24 = 1 by norm_num)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at h
  have e : (23/24 : ℝ) * 1 + 1/24 * 2 = 1/24 + 1 := by norm_num
  rw [e, Real.Gamma_add_one (by norm_num)] at h
  linarith

end OMA_H_S

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507170.main) := by
  intro h
  have s2 : (1.4142:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have s2u : Real.sqrt 2 ≤ 1.4143 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have s3 : (1.732:ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have s3u : Real.sqrt 3 ≤ 1.7321 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have sp : (1.772:ℝ) ≤ Real.sqrt Real.pi :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d4])
  have K1 := OMA_H_S.K_ge (1 / Real.sqrt 2) (by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have K2 := OMA_H_S.K_ge ((Real.sqrt 3 - 1) / (2 * Real.sqrt 2)) (by
    have a : 0 ≤ (Real.sqrt 3 - 1) / (2 * Real.sqrt 2) := div_nonneg (by linarith) (by positivity)
    have b : (Real.sqrt 3 - 1) / (2 * Real.sqrt 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith)
  have K3 := OMA_H_S.K_ge ((2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2)) (by
    have a : 0 ≤ (2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2) :=
      mul_nonneg (by linarith) (by linarith)
    have b : (2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2) < 1 := by
      nlinarith
    nlinarith)
  have p : (1.5707:ℝ) ≤ Real.pi/2 := by linarith [Real.pi_gt_d4]
  have k1 := p.trans K1
  have k2 := p.trans K2
  have k3 := p.trans K3
  have t2 : (2:ℝ)^29 * 1.587 ≤ (2 : ℝ) ^ ((89 : ℝ) / 3) := by
    have e : (89:ℝ)/3 = (29:ℕ) + (2:ℝ)/3 := by norm_num
    rw [e, Real.rpow_add (by norm_num), Real.rpow_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((2:ℝ)^((2:ℝ)/3)), ← Real.rpow_mul (by norm_num)]
    norm_num
  have t3 : (3:ℝ)^6 * 1.316 ≤ (3 : ℝ) ^ ((25 : ℝ) / 4) := by
    have e : (25:ℝ)/4 = (6:ℕ) + (1:ℝ)/4 := by norm_num
    rw [e, Real.rpow_add (by norm_num), Real.rpow_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((3:ℝ)^((1:ℝ)/4)), ← Real.rpow_mul (by norm_num)]
    norm_num
  have a1 : (2.4142:ℝ) ≤ Real.sqrt 2 + 1 := by linarith
  have a2 : (0.732:ℝ) ≤ Real.sqrt 3 - 1 := by linarith
  have R : (2:ℝ)^29 * 1.587 * ((3:ℝ)^6 * 1.316) * 2.4142^6 * 0.732^3 * 1.5707^3 * 1.5707^4 * 1.5707^6 ≤
      (2 : ℝ) ^ ((89 : ℝ) / 3) * (3 : ℝ) ^ ((25 : ℝ) / 4) *
        (Real.sqrt 2 + 1) ^ 6 * (Real.sqrt 3 - 1) ^ 3 *
        OMA.S_mo_507170.ellipticK (1 / Real.sqrt 2) ^ 3 *
        OMA.S_mo_507170.ellipticK ((Real.sqrt 3 - 1) / (2 * Real.sqrt 2)) ^ 4 *
        OMA.S_mo_507170.ellipticK ((2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2)) ^ 6 := by
    gcongr
  have L : Real.Gamma ((1 : ℝ) / 24) ^ 12 / Real.sqrt Real.pi ≤ 24^12 / 1.772 := by
    have g0 : 0 ≤ Real.Gamma ((1:ℝ)/24) := (Real.Gamma_pos_of_pos (by norm_num)).le
    gcongr
    exact OMA_H_S.G_le
  rw [h] at L
  have := R.trans L
  norm_num at this
