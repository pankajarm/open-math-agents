import OMAStatements.S_mo_381709
import Mathlib

namespace OMA.W200

open Filter MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_381709

theorem band_meas {α : Type*} [MeasurableSpace α] {u : α → ℝ} (hu : Measurable u) (n : ℤ) :
    MeasurableSet (band u n) := by
  have ha : Measurable (fun x => |u x|) := continuous_abs.measurable.comp hu
  exact (measurableSet_le measurable_const ha).inter (measurableSet_lt ha measurable_const)

theorem band_eq {α : Type*} {u : α → ℝ} {x : α} {n m : ℤ}
    (hn : x ∈ band u n) (hm : x ∈ band u m) : n = m := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have a : n < m + 1 := (zpow_lt_zpow_iff_right₀ h2).1 (lt_of_le_of_lt hn.1 hm.2)
  have b : m < n + 1 := (zpow_lt_zpow_iff_right₀ h2).1 (lt_of_le_of_lt hm.1 hn.2)
  omega

noncomputable def F {α : Type*} (φ : ℝ → ℝ) (u : α → ℝ) (s : ℝ) (x : α) : ℝ≥0∞ :=
  ∑' n : ℤ, (band u n).indicator (fun _ => ENNReal.ofReal (φ ((2 : ℝ) ^ n / s))) x

theorem F_of_mem {α : Type*} (φ : ℝ → ℝ) (u : α → ℝ) (s : ℝ) {x : α} {n : ℤ}
    (hn : x ∈ band u n) : F φ u s x = ENNReal.ofReal (φ ((2 : ℝ) ^ n / s)) := by
  unfold F
  rw [tsum_eq_single n]
  · simp [hn]
  · intro m hm
    have : x ∉ band u m := fun h => hm (band_eq h hn)
    simp [this]

theorem F_of_not {α : Type*} (φ : ℝ → ℝ) (u : α → ℝ) (s : ℝ) {x : α}
    (h : ∀ n, x ∉ band u n) : F φ u s x = 0 := by
  unfold F
  simp [h]

theorem F_le {α : Type*} (φ : ℝ → ℝ) (u : α → ℝ) (s : ℝ) (hs : 0 < s)
    (hmono : MonotoneOn φ (Ici 0)) (x : α) :
    F φ u s x ≤ ENNReal.ofReal (φ (|u x| / s)) := by
  by_cases h : ∃ n, x ∈ band u n
  · obtain ⟨n, hn⟩ := h
    rw [F_of_mem φ u s hn]
    apply ENNReal.ofReal_le_ofReal
    apply hmono
    · exact div_nonneg (zpow_nonneg (by norm_num) _) hs.le
    · exact div_nonneg (abs_nonneg _) hs.le
    · exact div_le_div_of_nonneg_right hn.1 hs.le
  · simp only [not_exists] at h
    rw [F_of_not φ u s h]
    exact zero_le

theorem le_F {α : Type*} (φ : ℝ → ℝ) (u : α → ℝ) (s : ℝ) (hs : 0 < s)
    (h0 : φ 0 = 0) (hmono : MonotoneOn φ (Ici 0)) (x : α) :
    ENNReal.ofReal (φ (|u x| / (2 * s))) ≤ F φ u s x := by
  by_cases hx : u x = 0
  · simp [hx, h0]
  · have hpos : 0 < |u x| := abs_pos.2 hx
    obtain ⟨n, hn⟩ := exists_mem_Ico_zpow hpos (by norm_num : (1 : ℝ) < 2)
    have hb : x ∈ band u n := ⟨hn.1, hn.2⟩
    rw [F_of_mem φ u s hb]
    apply ENNReal.ofReal_le_ofReal
    refine hmono (show (0 : ℝ) ≤ |u x| / (2 * s) by positivity)
      (show (0 : ℝ) ≤ (2 : ℝ) ^ n / s by positivity) ?_
    · have : (2 : ℝ) ^ n / s = (2 : ℝ) ^ (n + 1) / (2 * s) := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        field_simp
      rw [this]
      exact div_le_div_of_nonneg_right hn.2.le (by positivity)

theorem seq_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (φ : ℝ → ℝ) {u : α → ℝ}
    (hu : Measurable u) (s : ℝ) :
    sequenceModular μ φ u s = ∫⁻ x, F φ u s x ∂μ := by
  unfold sequenceModular F
  rw [lintegral_tsum]
  · congr 1
    ext n
    rw [lintegral_indicator_const (band_meas hu n)]
  · intro n
    exact (measurable_const.indicator (band_meas hu n)).aemeasurable

end OMA.W200

open Filter MeasureTheory Set OMA.W200
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_381709.main := by
  intro d φ u h0 _ hmono hconv _ _ _ _ hu hfin
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  set mset := {s : ℝ | 0 < s ∧ OMA.S_mo_381709.modular μ φ u s ≤ 1}
  set qset := {s : ℝ | 0 < s ∧ OMA.S_mo_381709.sequenceModular μ φ u s ≤ 1}
  have hsub : mset ⊆ qset := by
    intro s hs
    refine ⟨hs.1, le_trans ?_ hs.2⟩
    rw [seq_eq μ φ hu s]
    exact lintegral_mono (fun x => F_le φ u s hs.1 hmono x)
  have hdouble : ∀ s ∈ qset, 2 * s ∈ mset := by
    intro s hs
    refine ⟨by linarith [hs.1], le_trans ?_ hs.2⟩
    rw [seq_eq μ φ hu s]
    exact lintegral_mono (fun x => le_F φ u s hs.1 h0 hmono x)
  have hne : mset.Nonempty := by
    obtain ⟨s0, hs0, hf⟩ := hfin
    set M := (OMA.S_mo_381709.modular μ φ u s0).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    set t : ℝ := 1 / (M + 1)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    refine ⟨s0 * (M + 1), by positivity, ?_⟩
    have hpt : ∀ x, ENNReal.ofReal (φ (|u x| / (s0 * (M + 1)))) ≤
        ENNReal.ofReal t * ENNReal.ofReal (φ (|u x| / s0)) := by
      intro x
      have hy : 0 ≤ |u x| / s0 := div_nonneg (abs_nonneg _) hs0.le
      have hc := hconv.2 (show |u x| / s0 ∈ Ici (0 : ℝ) from hy)
        (Set.mem_Ici.2 (le_refl (0 : ℝ))) ht0 (by linarith : 0 ≤ 1 - t)
        (by ring : t + (1 - t) = 1)
      simp only [smul_eq_mul, mul_zero, add_zero, h0] at hc
      rw [← ENNReal.ofReal_mul ht0]
      apply ENNReal.ofReal_le_ofReal
      have : |u x| / (s0 * (M + 1)) = t * (|u x| / s0) := by
        simp only [t]; field_simp
      rw [this]; exact hc
    calc OMA.S_mo_381709.modular μ φ u (s0 * (M + 1))
        ≤ ∫⁻ x, ENNReal.ofReal t * ENNReal.ofReal (φ (|u x| / s0)) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal t * OMA.S_mo_381709.modular μ φ u s0 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (t * M) := by
          rw [ENNReal.ofReal_mul ht0, ENNReal.ofReal_toReal hf.ne]
      _ ≤ 1 := by
          apply ENNReal.ofReal_le_one.2
          simp only [t]
          rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
          linarith
  have hbm : BddBelow mset := ⟨0, fun s hs => hs.1.le⟩
  have hbq : BddBelow qset := ⟨0, fun s hs => hs.1.le⟩
  have hqne : qset.Nonempty := hne.mono hsub
  refine ⟨?_, ?_⟩
  · show sInf mset / 2 ≤ sInf qset
    apply le_csInf hqne
    intro s hs
    have := csInf_le hbm (hdouble s hs)
    linarith
  · exact csInf_le_csInf hbq hne hsub
