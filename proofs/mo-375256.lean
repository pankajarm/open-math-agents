import OMAStatements.S_mo_375256
import Mathlib
namespace OMA_H_O
open MeasureTheory Set OMA.S_mo_375256.HardyGamma
open scoped ENNReal

theorem star_anti (k : ℝ → ℝ≥0∞) : Antitone (starFun k) := by
  intro s s' h
  unfold starFun
  apply sInf_le_sInf
  intro a ha
  exact le_trans (show _ ≤ ENNReal.ofReal s from ha) (ENNReal.ofReal_le_ofReal h)

theorem hardy_mono (k h : ℝ → ℝ≥0∞) : Monotone (hardy k h) := by
  intro t t' ht
  unfold hardy
  refine (lintegral_mono fun y => ?_).trans (lintegral_mono_set (Ioo_subset_Ioo_right ht))
  exact mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right ht)) _

noncomputable def F (k h : ℝ → ℝ≥0∞) (y s : ℝ) : ℝ≥0∞ :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}.indicator (fun p => h p.1 * starFun k p.2) (y, s)

theorem bound (k h w : ℝ → ℝ≥0∞) (hh : Measurable h)
    (hw : ∀ s : ℝ, 0 < s → ENNReal.ofReal s * starFun k s ≤ w s) (t : ℝ) :
    hardy k h t ≤ gammaOne w h := by
  have hk : Measurable (starFun k) := (star_anti k).measurable
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  have hF : Measurable (Function.uncurry (F k h)) :=
    ((hh.comp measurable_fst).mul (hk.comp measurable_snd)).indicator hS
  calc hardy k h t ≤ ∫⁻ y in Ioo 0 t, ∫⁻ s, F k h y s := by
        unfold hardy
        refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
        rw [← lintegral_const_mul _ hk, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ Ioo y t
        · have : (y, s) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := ⟨hy.1, hs.1⟩
          rw [indicator_of_mem hs, F, indicator_of_mem this]
        · rw [indicator_of_notMem hs]; exact bot_le
    _ ≤ ∫⁻ y, ∫⁻ s, F k h y s := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s, ∫⁻ y, F k h y s := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ gammaOne w h := by
        unfold gammaOne
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_mono fun s => ?_
        by_cases hs : 0 < s
        · rw [indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs)]
          have e : ∀ y, F k h y s = (Ioo 0 s).indicator (fun y => h y * starFun k s) y := by
            intro y
            by_cases hy : y ∈ Ioo 0 s
            · have : (y, s) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := hy
              rw [indicator_of_mem hy, F, indicator_of_mem this]
            · have : (y, s) ∉ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := hy
              rw [indicator_of_notMem hy, F, indicator_of_notMem this]
          simp only [e]
          rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ hh]
          have h0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
          have h1 : (∫⁻ y in Ioo 0 s, h y) / ENNReal.ofReal s ≤ maximalMean h s := by
            unfold maximalMean
            refine ENNReal.div_le_div_right ?_ _
            exact le_iSup₂_of_le (Ioo 0 s) measurableSet_Ioo
              (le_iSup₂_of_le Ioo_subset_Ioi_self (by rw [Real.volume_Ioo, sub_zero]) le_rfl)
          calc (∫⁻ y in Ioo 0 s, h y) * starFun k s
              = (∫⁻ y in Ioo 0 s, h y) / ENNReal.ofReal s * ENNReal.ofReal s * starFun k s := by
                rw [ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top]
            _ = (ENNReal.ofReal s * starFun k s) * ((∫⁻ y in Ioo 0 s, h y) / ENNReal.ofReal s) := by
                rw [mul_assoc, mul_comm]
            _ ≤ _ := mul_le_mul' (hw s hs) h1
        · have e : ∀ y, F k h y s = 0 := by
            intro y
            refine indicator_of_notMem ?_ _
            rintro ⟨h1, h2⟩
            exact hs (lt_trans h1 h2)
          simp [e]

theorem mm (f : ℝ → ℝ≥0∞) (B : ℝ≥0∞) (hf : ∀ t, f t ≤ B) (s : ℝ) : maximalMean f s ≤ B := by
  unfold maximalMean
  refine ENNReal.div_le_of_le_mul ?_
  refine iSup₂_le fun E _ => iSup₂_le fun _ hE => ?_
  calc ∫⁻ x in E, f x ≤ ∫⁻ _ in E, B := lintegral_mono fun x => hf x
    _ = B * volume E := setLIntegral_const _ _
    _ ≤ _ := mul_le_mul' le_rfl hE
end OMA_H_O

open MeasureTheory Set OMA.S_mo_375256.HardyGamma in
theorem OMA.solution : type_of% @OMA.S_mo_375256.main := by
  intro k h w v _ hh _ hv hw hvi hg
  have key : gammaOne v (hardy k h) ≤ (∫⁻ s in Ioi (0 : ℝ), v s) * gammaOne w h := by
    rw [← lintegral_mul_const _ hv]
    exact lintegral_mono fun s => mul_le_mul' le_rfl (OMA_H_O.mm _ _ (OMA_H_O.bound k h w hh hw) s)
  exact ⟨(OMA_H_O.hardy_mono k h).measurable, key, key.trans_lt (ENNReal.mul_lt_top hvi hg)⟩
