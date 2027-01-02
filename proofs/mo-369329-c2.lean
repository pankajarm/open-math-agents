import OMAStatements.S_mo_369329_c2
import Mathlib

namespace W369329

open MeasureTheory Set

lemma shift (f : ℝ → ENNReal) (c : ℝ) :
    ∫⁻ x in Ioc (0 : ℝ) 1, f (x + c) = ∫⁻ y in Ioc c (c + 1), f y := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  conv_rhs => rw [← lintegral_add_right_eq_self _ c]
  congr 1
  funext x
  have hx : x ∈ Ioc (0 : ℝ) 1 ↔ x + c ∈ Ioc c (c + 1) := by
    simp only [mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  by_cases h : x ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem (hx.1 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hx.2 h'))]

lemma key (f : ℝ → ENNReal) (hf : AEMeasurable f) :
    ∫⁻ x in Ioc (0 : ℝ) 1, ∑' n : ℤ, f (x - n) = ∫⁻ x, f x := by
  have hm : ∀ n : ℤ, AEMeasurable (fun x : ℝ => f (x - n)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun n => (hf.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving).restrict
  rw [lintegral_tsum hm]
  have h1 : ∀ n : ℤ, ∫⁻ x in Ioc (0 : ℝ) 1, f (x - n) =
      ∫⁻ y in Ioc ((0 : ℝ) + ((-n : ℤ) : ℝ)) ((0 : ℝ) + ((-n : ℤ) : ℝ) + 1), f y := by
    intro n
    have := shift f (-(n : ℝ))
    simp only [sub_eq_add_neg, Int.cast_neg, zero_add]
    exact this
  simp_rw [h1]
  have hneg := (Equiv.neg ℤ).tsum_eq (fun m : ℤ =>
      ∫⁻ y in Ioc ((0 : ℝ) + (m : ℝ)) ((0 : ℝ) + (m : ℝ) + 1), f y)
  simp only [Equiv.neg_apply] at hneg
  rw [hneg]
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_intCast (0 : ℝ)),
    iUnion_Ioc_add_intCast, Measure.restrict_univ]

end W369329

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_369329_c2.main := by
  refine ⟨fun f hf => W369329.key f hf.aemeasurable, fun f hf => ?_⟩
  have hfe : AEMeasurable (fun y => ‖f y‖ₑ) := hf.aestronglyMeasurable.enorm
  have hK := W369329.key (fun y => ‖f y‖ₑ) hfe
  have hfin : ∫⁻ x, ‖f x‖ₑ ≠ ⊤ := hf.2.ne
  have hsm : ∀ n : ℤ, AEStronglyMeasurable (fun x : ℝ => f (x - n))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun n => (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving).restrict
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hG : AEMeasurable (fun x : ℝ => ∑' n : ℤ, ‖f (x - n)‖ₑ)
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      AEMeasurable.ennreal_tsum fun n => (hsm n).enorm
    have hlt := ae_lt_top' hG (by rw [hK]; exact hfin)
    filter_upwards [hlt] with x hx
    have h2 : (∑' n : ℤ, ((‖f (x - n)‖₊ : NNReal) : ENNReal)) ≠ ⊤ := by
      simpa [enorm_eq_nnnorm] using hx.ne
    have h3 := ENNReal.tsum_coe_ne_top_iff_summable.1 h2
    simpa using NNReal.summable_coe.2 h3
  · intro x
    unfold OMA.S_mo_369329_c2.per
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => f (x + 1 - n))]
    congr 1
    funext m
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    congr 1
    ring
  · calc (∫⁻ x in Ioc (0 : ℝ) 1, ‖OMA.S_mo_369329_c2.per f x‖ₑ)
        ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ∑' n : ℤ, ‖f (x - n)‖ₑ :=
          lintegral_mono fun x => enorm_tsum_le_tsum_enorm
      _ = ∫⁻ x, ‖f x‖ₑ := hK
  · unfold OMA.S_mo_369329_c2.per
    have hsum : ∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) 1, ‖f (x - n)‖ₑ ≠ ⊤ := by
      rw [← lintegral_tsum fun n => (hsm n).enorm, hK]
      exact hfin
    rw [integral_tsum hsm hsum]
    have hH := hf.hasSum_intervalIntegral_comp_add_int
    simp_rw [intervalIntegral.integral_of_le zero_le_one] at hH
    rw [← hH.tsum_eq, ← (Equiv.neg ℤ).tsum_eq]
    congr 1
    funext n
    simp [sub_eq_add_neg]
