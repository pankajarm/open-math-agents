import OMAStatements.S_mo_489424_c2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

open Filter Topology PowerSeries OMA.S_mo_489424_c2

namespace NilpotentJets

variable {k : Type} [NormedField k] {m : ℕ}

private lemma truncEq {f g : PowerSeries k} (e : jet m f = jet m g) :
    trunc m f = trunc m g := by
  apply Polynomial.ext
  intro i
  rw [coeff_trunc, coeff_trunc]
  split
  · rename_i h
    exact congrFun e ⟨i,h⟩
  · rfl

private lemma shift {r : ℝ} (hr : 1 ≤ r) (f g h : PowerSeries k)
    (hf : decays r f) (hg : decays r g) (he : f - g = X^m * h) : decays r h := by
  have pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hd : decays r (f-g) := by
    unfold decays at *
    refine squeeze_zero (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg pos.le _))
      (fun i => ?_) (show Tendsto (fun i => ‖coeff i f‖ * r^i + ‖coeff i g‖ * r^i)
        atTop (𝓝 0) by simpa only [add_zero] using hf.add hg)
    rw [map_sub, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg pos.le i)
  rw [he] at hd
  unfold decays at *
  have t := (hd.comp (tendsto_add_atTop_nat m)).div_const (r^m)
  simpa only [Function.comp_def, coeff_X_pow_mul, pow_add, ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero m pos.ne'), zero_div] using t

end NilpotentJets

open NilpotentJets

theorem OMA.solution : type_of% @OMA.S_mo_489424_c2.main := by
  intro k _ _ m hm
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have h := congrFun he ⟨1, by omega⟩
    exact one_ne_zero (by simpa [jet] using h : (1 : k) = 0)
  · funext i
    exact X_pow_dvd_iff.mp (dvd_refl ((X : PowerSeries k)^m)) _ i.isLt
  · intro a
    let f : PowerSeries k := PowerSeries.mk (fun i => if h : i < m then a ⟨i,h⟩ else 0)
    have tail (i) (h : m ≤ i) : coeff i f = 0 := by simp [f, Nat.not_lt.mpr h]
    have hj : jet m f = a := by funext i; simp [f, jet, i.isLt]
    refine ⟨f, hj, tail, fun r => ?_, fun C hc => ⟨?_,?_⟩⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with i hi
      simp [tail i hi]
    · intro ha i
      by_cases hi : i < m
      · rw [← hj] at ha
        exact ha ⟨i,hi⟩
      · rw [tail i (le_of_not_gt hi), norm_zero]
        exact hc
    · intro hf i
      rw [← hj]
      exact hf _
  · intro r hr f g hf hg
    constructor
    · intro e
      have hdiv : X^m ∣ (f-g) := X_pow_dvd_iff.mpr (fun i hi => by
        rw [map_sub, sub_eq_zero]
        exact congrFun e ⟨i,hi⟩)
      obtain ⟨h, hh⟩ := hdiv
      exact ⟨h, shift hr f g h hf hg hh, hh⟩
    · rintro ⟨h, _, hh⟩
      funext i
      have he := X_pow_dvd_iff.mp (show X^m ∣ (f-g) from ⟨_,hh⟩) _ i.isLt
      rw [map_sub, sub_eq_zero] at he
      exact he
  · intro f g f' g' hf hg
    funext i
    unfold jet
    rw [coeff_mul_eq_coeff_trunc_mul_trunc f g i.isLt,
      coeff_mul_eq_coeff_trunc_mul_trunc f' g' i.isLt, truncEq hf, truncEq hg]
