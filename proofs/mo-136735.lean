import OMAStatements.S_mo_136735
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213W2C

open MeasureTheory Set

theorem ioc_int (a : ℝ) (ha : -1 < a) :
    IntegrableOn (fun t : ℝ => t ^ a) (Ioc 0 1) ∧ ∫ t in Ioc (0 : ℝ) 1, t ^ a = 1 / (a + 1) := by
  have hii := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) ha
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hii, ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl ha)]
  rw [Real.zero_rpow (by linarith), Real.one_rpow]
  ring

theorem solution' : type_of% @OMA.S_mo_136735.main := by
  intro X _ _ α s M normV normAv g hα0 hα1 hs hM hV hA hg hgA hgV
  set f : ℝ → ℝ := fun t => ‖t ^ (1 - α) • g t‖ ^ s / t with hf
  have hs0 : 0 < s := by linarith
  -- pointwise formula
  have hnorm : ∀ t : ℝ, 0 < t → ‖t ^ (1 - α) • g t‖ = t ^ (1 - α) * ‖g t‖ := by
    intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hb1 : ∀ t : ℝ, 0 < t → f t ≤ (M * normAv) ^ s * t ^ ((1 - α) * s - 1) := by
    intro t ht
    simp only [hf]
    rw [hnorm t ht, Real.rpow_sub_one ht.ne', mul_div_assoc']
    apply div_le_div_of_nonneg_right _ ht.le
    rw [Real.rpow_mul ht.le,
      ← Real.mul_rpow (mul_nonneg hM hA) (Real.rpow_nonneg ht.le _)]
    apply Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)) _ hs0.le
    rw [mul_comm (M * normAv)]
    exact mul_le_mul_of_nonneg_left (hgA t ht) (Real.rpow_nonneg ht.le _)
  have hb2 : ∀ t : ℝ, 0 < t → f t ≤ (M * normV) ^ s * t ^ (-α * s - 1) := by
    intro t ht
    simp only [hf]
    rw [hnorm t ht, Real.rpow_sub_one ht.ne', mul_div_assoc']
    apply div_le_div_of_nonneg_right _ ht.le
    have he : t ^ (1 - α) * ‖g t‖ = t ^ (-α) * (t * ‖g t‖) := by
      rw [show (1 - α) = -α + 1 by ring, Real.rpow_add ht, Real.rpow_one]; ring
    rw [he, Real.rpow_mul ht.le, ← Real.mul_rpow (mul_nonneg hM hV) (Real.rpow_nonneg ht.le _)]
    apply Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ht.le _)
      (mul_nonneg ht.le (norm_nonneg _))) _ hs0.le
    rw [mul_comm (M * normV)]
    exact mul_le_mul_of_nonneg_left (hgV t ht) (Real.rpow_nonneg ht.le _)
  have hcont : ContinuousOn f (Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ => t ^ (1 - α)) (Ioi 0) := by
      intro t ht
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))).continuousWithinAt
    have h2 := (h1.smul hg).norm
    have h3 := h2.rpow_const (p := s) (fun _ _ => Or.inr hs0.le)
    exact h3.div continuousOn_id (fun t ht => ne_of_gt ht)
  have hmeas : ∀ u ⊆ Ioi (0 : ℝ), MeasurableSet u →
      AEStronglyMeasurable f (volume.restrict u) := by
    intro u hu hmu
    exact (hcont.mono hu).aestronglyMeasurable hmu
  have hfnn : ∀ t : ℝ, 0 < t → 0 ≤ f t := fun t ht =>
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ht.le
  have hα' : 0 < 1 - α := by linarith
  have hr1 : -1 < (1 - α) * s - 1 := by nlinarith
  have hr2 : -α * s - 1 < -1 := by nlinarith
  obtain ⟨hI1, hV1⟩ := ioc_int _ hr1
  have hI2 := integrableOn_Ioi_rpow_of_lt hr2 zero_lt_one
  have hV2 := integral_Ioi_rpow_of_lt hr2 zero_lt_one
  have hbd1 : IntegrableOn (fun t => (M * normAv) ^ s * t ^ ((1 - α) * s - 1)) (Ioc 0 1) :=
    hI1.const_mul _
  have hbd2 : IntegrableOn (fun t => (M * normV) ^ s * t ^ (-α * s - 1)) (Ioi 1) :=
    hI2.const_mul _
  have hf1 : IntegrableOn f (Ioc 0 1) := by
    refine Integrable.mono' hbd1 (hmeas _ Ioc_subset_Ioi_self measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ ?_)
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnn t ht.1)]
    exact hb1 t ht.1
  have hf2 : IntegrableOn f (Ioi 1) := by
    refine Integrable.mono' hbd2 (hmeas _ (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ ?_)
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnn t ht0)]
    exact hb2 t ht0
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi le_rfl
  refine ⟨?_, ?_⟩
  · rw [hunion]; exact hf1.union hf2
  · rw [hunion, setIntegral_union hdisj measurableSet_Ioi hf1 hf2]
    have e1 : ∫ t in Ioc (0 : ℝ) 1, f t ≤ (M * normAv) ^ s / ((1 - α) * s) := by
      calc ∫ t in Ioc (0 : ℝ) 1, f t
          ≤ ∫ t in Ioc (0 : ℝ) 1, (M * normAv) ^ s * t ^ ((1 - α) * s - 1) :=
            setIntegral_mono_on hf1 hbd1 measurableSet_Ioc (fun t ht => hb1 t ht.1)
        _ = (M * normAv) ^ s / ((1 - α) * s) := by
            rw [integral_const_mul, hV1]; ring_nf
    have e2 : ∫ t in Ioi (1 : ℝ), f t ≤ (M * normV) ^ s / (α * s) := by
      calc ∫ t in Ioi (1 : ℝ), f t
          ≤ ∫ t in Ioi (1 : ℝ), (M * normV) ^ s * t ^ (-α * s - 1) :=
            setIntegral_mono_on hf2 hbd2 measurableSet_Ioi
              (fun t ht => hb2 t (lt_trans zero_lt_one ht))
        _ = (M * normV) ^ s / (α * s) := by
            rw [integral_const_mul, hV2, Real.one_rpow]
            have : α * s ≠ 0 := by positivity
            field_simp
            ring
    linarith

end OMA.X213W2C

theorem OMA.solution : type_of% @OMA.S_mo_136735.main := OMA.X213W2C.solution'
