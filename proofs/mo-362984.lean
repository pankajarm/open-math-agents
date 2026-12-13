import OMAStatements.S_mo_362984
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_362984

open MeasureTheory

theorem aux_set (a : ℝ) (ha : 0 < a) (t : ℝ) (ht : 0 < t) :
    {x : ℝ | t < |x| ^ (-a)} = Set.Ioo (-(t ^ (-(1 / a)))) (t ^ (-(1 / a))) \ {0} := by
  set c := t ^ (-(1 / a)) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos ht _
  have hct : c ^ (-a) = t := by
    rw [hc, ← Real.rpow_mul ht.le]
    have : -(1 / a) * -a = 1 := by field_simp
    rw [this, Real.rpow_one]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff]
  by_cases hx : x = 0
  · subst hx
    simp only [abs_zero, not_true_eq_false, and_false, iff_false, not_lt]
    rw [Real.zero_rpow (by linarith)]
    exact ht.le
  · have hxpos : 0 < |x| := abs_pos.mpr hx
    rw [← hct, Real.rpow_lt_rpow_iff_of_neg hcpos hxpos (by linarith)]
    simp only [hx, not_false_eq_true, and_true]
    rw [abs_lt]

theorem aux_vol (a : ℝ) (ha : 0 < a) (t : ℝ) (ht : 0 < t) :
    volume {x : ℝ | t < |x| ^ (-a)} = ENNReal.ofReal (2 * t ^ (-(1 / a))) := by
  rw [aux_set a ha t ht, measure_sdiff_null (Real.volume_singleton), Real.volume_Ioo]
  congr 1; ring

theorem aux_two (a : ℝ) (ha : 0 < a) (t : ℝ) (ht : 0 < t) :
    t * (volume {x : ℝ | t < |x| ^ (-a)}).toReal ^ a = (2 : ℝ) ^ a := by
  have hcpos : 0 < t ^ (-(1 / a)) := Real.rpow_pos_of_pos ht _
  rw [aux_vol a ha t ht, ENNReal.toReal_ofReal (by positivity),
    Real.mul_rpow (by norm_num) hcpos.le, ← Real.rpow_mul ht.le]
  have : -(1 / a) * a = -1 := by field_simp
  rw [this, Real.rpow_neg_one]
  field_simp

theorem aux_three (a : ℝ) (ha : 0 < a) :
    ¬ Integrable (fun x : ℝ => (|x| ^ (-a)) ^ (1 / a)) volume := by
  intro h
  have h1 : IntegrableOn (fun x : ℝ => (|x| ^ (-a)) ^ (1 / a)) (Set.Ioc 0 1) volume :=
    h.integrableOn
  have h2 : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 1) volume := by
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioc
    have hx0 : 0 < x := hx.1
    show (|x| ^ (-a)) ^ (1 / a) = x⁻¹
    rw [abs_of_pos hx0, ← Real.rpow_mul hx0.le]
    have : -a * (1 / a) = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
  have h3 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h2
  rw [intervalIntegrable_inv_iff] at h3
  rcases h3 with h3 | h3
  · norm_num at h3
  · exact h3 (Set.left_mem_uIcc)

theorem aux_all :
    ∀ (a : ℝ), 0 < a →
      (∀ t : ℝ, 0 < t →
        MeasureTheory.volume {x : ℝ | t < |x| ^ (-a)} =
          ENNReal.ofReal (2 * t ^ (-(1 / a)))) ∧
      (∀ t : ℝ, 0 < t →
        t * (MeasureTheory.volume {x : ℝ | t < |x| ^ (-a)}).toReal ^ a = (2 : ℝ) ^ a) ∧
      ¬ MeasureTheory.Integrable (fun x : ℝ => (|x| ^ (-a)) ^ (1 / a)) MeasureTheory.volume :=
  fun a ha => ⟨aux_vol a ha, aux_two a ha, aux_three a ha⟩

end OMA.S_mo_362984

theorem OMA.solution : type_of% @OMA.S_mo_362984.main := OMA.S_mo_362984.aux_all
