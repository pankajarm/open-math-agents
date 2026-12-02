import OMAStatements.S_mo_202001
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_202001.main := by
  intro M _ vol h f K p hh hf hp hK hint
  have hfm : AEMeasurable (fun y => ‖f y‖ₑ) vol := hf.enorm
  have hp0 : (0:ℝ) < p := by linarith
  rcases eq_or_lt_of_le hp with h1 | h1
  · subst h1
    simp only [eLpNorm', ENNReal.rpow_one, div_one]
    calc (∫⁻ y, h y * ‖f y‖ₑ ∂vol) ≤ ∫⁻ y, K * ‖f y‖ₑ ∂vol :=
          lintegral_mono (fun y => by gcongr; exact hK y)
      _ = K * ∫⁻ y, ‖f y‖ₑ ∂vol := lintegral_const_mul'' K hfm
  · set q := Real.conjExponent p
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent h1
    have hqp := hpq.symm
    have hq0 : 0 < q := hqp.pos
    have hsum : 1 / q + 1 / p = 1 := by simpa using hqp.one_div_add_one_div
    have key := ENNReal.lintegral_mul_le_Lp_mul_Lq vol hqp
      (f := fun y => h y ^ (1 / q)) (g := fun y => h y ^ (1 / p) * ‖f y‖ₑ)
      (hh.pow_const _).aemeasurable (((hh.pow_const _).aemeasurable).mul hfm)
    have e1 : ∀ y, ((fun y => h y ^ (1 / q)) * (fun y => h y ^ (1 / p) * ‖f y‖ₑ)) y
        = h y * ‖f y‖ₑ := by
      intro y
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum,
        ENNReal.rpow_one]
    have e2 : ∀ y, (h y ^ (1 / q)) ^ q = h y := by
      intro y
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    have e3 : ∀ y, (h y ^ (1 / p) * ‖f y‖ₑ) ^ p = h y * ‖f y‖ₑ ^ p := by
      intro y
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    simp only [e1, e2, e3] at key
    refine key.trans ?_
    have b1 : (∫⁻ y, h y ∂vol) ^ (1 / q) ≤ 1 :=
      ENNReal.rpow_le_one hint (by positivity)
    have b2 : (∫⁻ y, h y * ‖f y‖ₑ ^ p ∂vol) ≤ K * ∫⁻ y, ‖f y‖ₑ ^ p ∂vol := by
      calc (∫⁻ y, h y * ‖f y‖ₑ ^ p ∂vol) ≤ ∫⁻ y, K * ‖f y‖ₑ ^ p ∂vol :=
            lintegral_mono (fun y => by gcongr; exact hK y)
        _ = K * ∫⁻ y, ‖f y‖ₑ ^ p ∂vol := lintegral_const_mul'' K (hfm.pow_const _)
    calc _ ≤ 1 * (K * ∫⁻ y, ‖f y‖ₑ ^ p ∂vol) ^ (1 / p) := by
          gcongr
      _ = K ^ (1 / p) * eLpNorm' f p vol := by
          rw [one_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), eLpNorm']
