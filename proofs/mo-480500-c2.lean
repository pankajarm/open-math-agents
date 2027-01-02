import OMAStatements.S_mo_480500_c2
import Mathlib

namespace P480500
open OMA.S_mo_480500_c2 MeasureTheory Set
open scoped Pointwise

/-- the vectors `v` for which `⟨v, E⟩` is not a null set -/
def S (E : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {v | volume ((fun p : ℝ × ℝ => p.1 * v.1 + p.2 * v.2) '' E) ≠ 0}

lemma cone (E : Set (ℝ × ℝ)) {r : ℝ} (hr : r ≠ 0) (v : ℝ × ℝ) : (r * v.1, r * v.2) ∈ S E ↔ v ∈ S E := by
  have : (fun p : ℝ × ℝ => p.1 * (r * v.1) + p.2 * (r * v.2)) '' E
      = r • ((fun p : ℝ × ℝ => p.1 * v.1 + p.2 * v.2) '' E) := by
    rw [← image_smul, image_image]
    refine image_congr fun p _ => ?_
    simp only [smul_eq_mul]; ring
  simp only [S, mem_ofPred_eq, this, Measure.addHaar_smul]
  simp [hr]

lemma zero_notMem (E : Set (ℝ × ℝ)) : ((0 : ℝ), (0 : ℝ)) ∉ S E := by
  simp only [S, mem_ofPred_eq, not_not]
  refine measure_mono_null (t := {0}) ?_ (by simp)
  rintro _ ⟨p, _, rfl⟩
  simp

lemma null_of_good {E : Set (ℝ × ℝ)} (h : NullProjections E) : volume (S E) = 0 := by
  rw [NullProjections, ae_restrict_iff' measurableSet_Icc, ae_iff] at h
  set N := {θ : ℝ | ¬ (θ ∈ Icc 0 Real.pi → volume (proj θ '' E) = 0)} with hN
  let P : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
  have h0 : volume ((univ : Set ℝ) ×ˢ N) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, h, mul_zero]
  have hP : Differentiable ℝ P := by fun_prop
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hP.differentiableOn h0)
  rintro ⟨x, y⟩ hv
  let z : ℂ := ⟨x, y⟩
  have hx : x = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hy : y = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have hz : ‖z‖ ≠ 0 := by
    intro h
    rw [hx, hy, h] at hv
    simp only [zero_mul] at hv
    exact zero_notMem E hv
  by_cases ha : 0 ≤ z.arg
  · refine ⟨(‖z‖, z.arg), ⟨trivial, ?_⟩, by simp only [P]; rw [← hx, ← hy]⟩
    have : (Real.cos z.arg, Real.sin z.arg) ∈ S E := (cone E hz _).1 (by rw [hx, hy] at hv; exact hv)
    simp only [hN, mem_ofPred_eq, Classical.not_imp]
    exact ⟨⟨ha, Complex.arg_le_pi z⟩, this⟩
  · refine ⟨(-‖z‖, z.arg + Real.pi), ⟨trivial, ?_⟩, ?_⟩
    · have : (Real.cos (z.arg + Real.pi), Real.sin (z.arg + Real.pi)) ∈ S E := by
        refine (cone E (neg_ne_zero.2 hz) _).1 ?_
        simp only [Real.cos_add_pi, Real.sin_add_pi, neg_mul_neg]
        rw [hx, hy] at hv; exact hv
      simp only [hN, mem_ofPred_eq, Classical.not_imp]
      push Not at ha
      exact ⟨⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, this⟩
    · simp only [P, Real.cos_add_pi, Real.sin_add_pi, neg_mul_neg]
      rw [← hx, ← hy]

lemma good_of_null {E : Set (ℝ × ℝ)} (h : volume (S E) = 0) : NullProjections E := by
  obtain ⟨T, hST, hTm, hT⟩ := exists_measurable_superset_of_null h
  have h1 := lintegral_comp_polarCoord_symm (T.indicator fun _ => 1)
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • T.indicator (fun _ => (1 : ENNReal)) (polarCoord.symm p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((measurable_const.indicator hTm).comp continuous_polarCoord_symm.measurable)
  rw [lintegral_indicator hTm, setLIntegral_const, hT, mul_zero, lintegral_eq_zero_iff' hm.aemeasurable] at h1
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  haveI : (ae (volume.restrict (Ioi (0:ℝ)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]; simp
  obtain ⟨r, hr, hr0⟩ := (h2.and (ae_restrict_mem measurableSet_Ioi)).exists
  have hr0 : (0:ℝ) < r := hr0
  have h3 : ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)), volume (proj θ '' E) = 0 := by
    filter_upwards [hr] with θ hθ
    by_contra hc
    have h4 : (Real.cos θ, Real.sin θ) ∈ S E := hc
    have h5 := hST ((cone E hr0.ne' _).2 h4)
    have h6 : ENNReal.ofReal r * T.indicator (fun _ => (1 : ENNReal)) (r * Real.cos θ, r * Real.sin θ) = 0 := hθ
    rw [indicator_of_mem h5, mul_one, ENNReal.ofReal_eq_zero] at h6
    linarith
  rw [NullProjections, Measure.restrict_congr_set (Ico_ae_eq_Icc (a := (0:ℝ)) (b := Real.pi)).symm]
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := (0:ℝ)) (b := Real.pi)).symm]
  refine ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ?_) h3
  linarith [Real.pi_pos]

lemma image_S (a b c d e f : ℝ) (E : Set (ℝ × ℝ)) (v : ℝ × ℝ) :
    v ∈ S ((fun p : ℝ × ℝ => (a * p.1 + b * p.2 + e, c * p.1 + d * p.2 + f)) '' E) ↔
      (a * v.1 + c * v.2, b * v.1 + d * v.2) ∈ S E := by
  have : (fun p : ℝ × ℝ => p.1 * v.1 + p.2 * v.2) ''
      ((fun p : ℝ × ℝ => (a * p.1 + b * p.2 + e, c * p.1 + d * p.2 + f)) '' E)
      = (fun t => t + (e * v.1 + f * v.2)) ''
        ((fun p : ℝ × ℝ => p.1 * (a * v.1 + c * v.2) + p.2 * (b * v.1 + d * v.2)) '' E) := by
    rw [image_image, image_image]
    refine image_congr fun p _ => ?_
    ring
  simp only [S, mem_ofPred_eq, this]
  rw [image_add_right, measure_preimage_add_right]

end P480500

open P480500 OMA.S_mo_480500_c2 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_480500_c2.main := by
  intro a b c d e f hD E
  obtain ⟨k, hk⟩ : ∃ k, (a * d - b * c) * k = 1 := ⟨_, mul_inv_cancel₀ hD⟩
  constructor
  · intro h
    refine good_of_null ?_
    let N : ℝ × ℝ → ℝ × ℝ := fun w =>
      ((d * w.1 - c * w.2) * k, (-b * w.1 + a * w.2) * k)
    have hN : Differentiable ℝ N := by fun_prop
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hN.differentiableOn (null_of_good h))
    intro v hv
    refine ⟨_, (image_S a b c d e f E v).1 hv, ?_⟩
    ext
    · simp only [N]; linear_combination v.1 * hk
    · simp only [N]; linear_combination v.2 * hk
  · intro h
    refine good_of_null ?_
    let M : ℝ × ℝ → ℝ × ℝ := fun v => (a * v.1 + c * v.2, b * v.1 + d * v.2)
    have hM : Differentiable ℝ M := by fun_prop
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hM.differentiableOn (null_of_good h))
    intro w hw
    have e1 : M ((d * w.1 - c * w.2) * k, (-b * w.1 + a * w.2) * k) = w := by
      ext
      · simp only [M]; linear_combination w.1 * hk
      · simp only [M]; linear_combination w.2 * hk
    exact ⟨_, (image_S a b c d e f E _).2 (by change M _ ∈ S E; rw [e1]; exact hw), e1⟩
