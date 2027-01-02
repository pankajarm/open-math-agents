import OMAStatements.S_mo_265362_c2
import Mathlib

namespace P3_mo_265362

lemma formula (F : ℝ → ℝ) (P : ℝ) (v : ℝ → ℝ) (hF : Continuous F)
    (hd : ∀ y, HasDerivAt (deriv v) (-F y) y) (h1 : deriv v 1 = P) (y : ℝ) :
    deriv v y = P + ∫ s in y..1, F s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := 1)
    (fun s _ => hd s) (hF.neg.intervalIntegrable y 1)
  rw [intervalIntegral.integral_neg, h1] at h
  linarith

end P3_mo_265362

theorem OMA.solution : type_of% @OMA.S_mo_265362_c2.main := by
  intro F P v hF _ hd _ h1
  have hform := P3_mo_265362.formula F P v hF hd h1
  refine ⟨fun y _ => hform y, ?_, ?_⟩
  · rintro y ⟨hy0, hy1⟩
    rw [hform y]
    have ha : |∫ s in y..1, F s| ≤ ∫ s in y..1, |F s| :=
      intervalIntegral.abs_integral_le_integral_abs hy1
    have hb : ∫ s in y..1, |F s| ≤ ∫ s in (0 : ℝ)..1, |F s| := by
      apply intervalIntegral.integral_mono_interval hy0 hy1 le_rfl
      · exact Filter.Eventually.of_forall fun s => abs_nonneg (F s)
      · exact hF.abs.intervalIntegrable 0 1
    calc |P + ∫ s in y..1, F s| ≤ |P| + |∫ s in y..1, F s| := abs_add_le _ _
      _ ≤ |P| + ∫ s in (0 : ℝ)..1, |F s| := by linarith
  · intro hF0 hP
    rw [hform 0]
    have habs : (fun s => |F s|) = F := funext fun s => abs_of_nonneg (hF0 s)
    rw [habs, abs_of_nonneg hP]
    have hI : 0 ≤ ∫ s in (0 : ℝ)..1, F s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s _ => hF0 s
    rw [abs_of_nonneg (by linarith)]
