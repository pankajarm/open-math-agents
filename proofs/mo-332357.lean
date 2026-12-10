import OMAStatements.S_mo_332357
import Mathlib

open MeasureTheory Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_332357.main := by
  intro V E _ _ _ _ _ _ _ _ μ _ T hT
  set n := Module.finrank ℝ V with hn
  have hnpos : 0 < n := Module.finrank_pos
  set A : Set V := {x | ‖T x‖ < 1} with hA
  set S : Set (sphere (0 : V) 1 × Ioi (0 : ℝ)) := {p | p.2.1 * ‖T p.1.1‖ < 1} with hS
  have hSm : MeasurableSet S := by
    have hc : Continuous fun p : sphere (0 : V) 1 × Ioi (0 : ℝ) => p.2.1 * ‖T p.1.1‖ := by
      fun_prop
    exact measurableSet_lt hc.measurable measurable_const
  have hpre : (homeomorphUnitSphereProd V) ⁻¹' S = ((↑) : ({0}ᶜ : Set V) → V) ⁻¹' A := by
    ext x
    have hx : 0 < ‖(x : V)‖ := norm_pos_iff.mpr x.2
    simp only [hS, hA, mem_preimage, mem_ofPred_eq, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe, map_smul, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr hx), ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  have mp := Measure.measurePreserving_homeomorphUnitSphereProd μ
  have h1 := mp.measure_preimage hSm.nullMeasurableSet
  rw [hpre, comap_subtype_coe_apply (measurableSet_singleton (0 : V)).compl,
    Subtype.image_preimage_coe, Measure.prod_apply hSm] at h1
  have h2 : μ A = μ ({0}ᶜ ∩ A) := by
    rw [inter_comm, ← sdiff_eq]
    exact (measure_sdiff_null (measure_singleton 0)).symm
  rw [h2, h1]
  apply lintegral_congr
  intro u
  have hu : 0 < ‖T (u : V)‖ := by
    apply norm_pos_iff.mpr
    intro h0
    have : (u : V) = 0 := hT (h0.trans T.map_zero.symm)
    have h3 := u.2
    rw [mem_sphere_zero_iff_norm, this, norm_zero] at h3
    exact zero_ne_one h3
  have hset : Prod.mk u ⁻¹' S = Iio ⟨‖T (u : V)‖⁻¹, inv_pos.mpr hu⟩ := by
    ext r
    simp only [hS, mem_preimage, mem_ofPred_eq, mem_Iio, ← Subtype.coe_lt_coe]
    rw [← one_div, lt_div_iff₀ hu]
  rw [hset, Measure.volumeIoiPow_apply_Iio]
  congr 2
  · rw [Nat.sub_add_cancel hnpos]
  · rw [Nat.cast_sub hnpos]; push_cast; ring
