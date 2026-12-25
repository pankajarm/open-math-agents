import OMAStatements.S_mo_309630
import Mathlib

namespace OMA_H_S
open MeasureTheory OMA.S_mo_309630

theorem part1 (n k : ℕ) (hk : 1 ≤ k)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (K : ℝ)
    (hA : LinearMap.det A.toLinearMap ≠ 0)
    (hK : ‖A‖ ^ n ≤ K * |LinearMap.det A.toLinearMap|)
    (ω : EuclideanSpace ℝ (Fin n) → Covector n k) :
    energy ((n : ℝ) / k) (pullback A ω) ≤ ENNReal.ofReal K * energy ((n : ℝ) / k) ω := by
  set d := LinearMap.det A.toLinearMap with hd
  have hdpos : 0 < |d| := abs_pos.mpr hA
  have hK0 : 0 ≤ K := by
    have : 0 ≤ K * |d| := le_trans (by positivity) hK
    exact nonneg_of_mul_nonneg_left this hdpos
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  set p : ℝ := (n : ℝ) / k with hp
  have hp0 : 0 ≤ p := by positivity
  have hpt : ∀ x, ‖pullback A ω x‖ₑ ^ p ≤ ENNReal.ofReal (K * |d|) * ‖ω (A x)‖ₑ ^ p := by
    intro x
    have h1 : ‖pullback A ω x‖ ≤ ‖ω (A x)‖ * ‖A‖ ^ k := by
      have := (ω (A x)).norm_compContinuousLinearMap_le A
      simpa [pullback] using this
    have h2 : ‖pullback A ω x‖ ^ p ≤ (K * |d|) * ‖ω (A x)‖ ^ p := by
      have := Real.rpow_le_rpow (norm_nonneg _) h1 hp0
      rw [Real.mul_rpow (norm_nonneg _) (by positivity)] at this
      have e : (‖A‖ ^ k) ^ p = ‖A‖ ^ n := by
        rw [← Real.rpow_natCast ‖A‖ k, ← Real.rpow_mul (norm_nonneg _), hp]
        rw [mul_div_cancel₀ _ hk0, Real.rpow_natCast]
      rw [e] at this
      refine this.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hK (by positivity)
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  unfold energy
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hcv : ∫⁻ x, ‖ω (A x)‖ₑ ^ p = ENNReal.ofReal |d⁻¹| * ∫⁻ y, ‖ω y‖ₑ ^ p := by
    let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      A.toLinearMap.equivOfDetNeZero hA
    have he : ⇑e = ⇑A := rfl
    have hm : MeasurableEmbedding (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
      rw [← he]
      exact e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ (Fin n))) hA
    have := hm.lintegral_map (μ := volume) (fun y => ‖ω y‖ₑ ^ p)
    rw [← this]
    have hc : (Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume)
        = ENNReal.ofReal |d⁻¹| • volume := hmap
    rw [hc, lintegral_smul_measure, smul_eq_mul]
  rw [hcv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [abs_inv, mul_assoc, mul_inv_cancel₀ hdpos.ne', mul_one]

theorem part2 (n k : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (ω : EuclideanSpace ℝ (Fin n) → Covector n k)
    (h0 : energy p ω ≠ 0) (htop : energy p ω ≠ ⊤)
    (hC : ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ t : ℝ, 0 < t →
          energy p (pullback (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ω)
            ≤ C * energy p ω) : p * k = n := by
  obtain ⟨C, hCt, hC⟩ := hC
  have key : ∀ t : ℝ, 0 < t → ENNReal.ofReal (t ^ (p * k - n)) ≤ C := by
    intro t ht
    have hpt : ∀ x, ‖pullback (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ω x‖ₑ ^ p
        = ENNReal.ofReal (t ^ (p * k)) * ‖ω (t • x)‖ₑ ^ p := by
      intro x
      have h1 : pullback (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ω x
          = (t ^ k) • ω (t • x) := by
        ext v
        have := (ω (t • x)).toContinuousMultilinearMap.map_smul_univ (fun _ => t) v
        simpa [pullback, Function.comp_def] using this
      rw [h1, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp]
      congr 1
      rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
        ← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_comm]
    have hcv : ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖ω (t • x)‖ₑ ^ p
        = ENNReal.ofReal (t ^ (-(n:ℝ))) * energy p ω := by
      have hm : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) => t • x) :=
        (Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding
      have := hm.lintegral_map (μ := volume) (fun y => ‖ω y‖ₑ ^ p)
      rw [← this, Measure.map_addHaar_smul volume ht.ne', lintegral_smul_measure, smul_eq_mul]
      unfold energy
      congr 2
      rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), Real.rpow_neg ht.le,
        Real.rpow_natCast]
    have h := hC t ht
    unfold energy at h
    simp_rw [hpt] at h
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcv, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht, ← sub_eq_add_neg] at h
    exact (ENNReal.mul_le_mul_iff_left h0 htop).mp h
  by_contra hne
  have ha : p * k - n ≠ 0 := sub_ne_zero.mpr hne
  set M : ℝ := C.toReal + 1 with hM
  have hMpos : 0 < M := by positivity
  have := key (M ^ (p * k - n)⁻¹) (by positivity)
  rw [← Real.rpow_mul hMpos.le, inv_mul_cancel₀ ha, Real.rpow_one] at this
  have h2 := ENNReal.toReal_mono hCt this
  rw [ENNReal.toReal_ofReal hMpos.le] at h2
  linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_309630.main :=
  ⟨OMA_H_S.part1, OMA_H_S.part2⟩
