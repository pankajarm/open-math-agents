import OMAStatements.S_mo_469748
import Mathlib

namespace W270B
open MeasureTheory Set OMA.S_mo_469748

lemma bw_pos (t : ℝ) : 0 < bandWeight t := by
  unfold bandWeight; positivity

lemma bw_lt_one (t : ℝ) : bandWeight t < 1 := by
  unfold bandWeight
  rw [inv_lt_one₀ (by positivity)]
  linarith [Real.exp_pos t]

lemma one_sub_bw (t : ℝ) : 1 - bandWeight t = Real.exp t * bandWeight t := by
  unfold bandWeight
  have : (1 + Real.exp t) ≠ 0 := by positivity
  field_simp
  ring

lemma bw_zero : bandWeight 0 = 1/2 := by
  unfold bandWeight; norm_num

lemma part1 : ∀ t x : ℝ, 0 < t → t < 1 →
  bandWeight t * (density 0 x ^ (1 - t) * density 1 x ^ t) =
    (bandWeight 0 ^ (1 - t) * bandWeight 1 ^ t) * density t x := by
  intro t x ht0 ht1
  have hLR : x ∈ leftBand → x ∉ rightBand := by
    intro h1 h2; simp only [leftBand, rightBand, mem_Icc] at h1 h2; linarith
  by_cases hL : x ∈ leftBand
  · simp only [density, if_pos hL]; ring
  · by_cases hR : x ∈ rightBand
    · simp only [density, if_neg hL, if_pos hR]
      rw [one_sub_bw, one_sub_bw, one_sub_bw, Real.exp_zero, one_mul]
      rw [Real.mul_rpow (Real.exp_pos 1).le (bw_pos 1).le, ← Real.exp_mul, one_mul]
      ring
    · simp only [density, if_neg hL, if_neg hR]
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      simp

lemma LR_disj : leftBand ∩ rightBand = ∅ := by
  ext x; simp only [leftBand, rightBand, mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
  intro h; linarith [h.1.2, h.2.1]

lemma vol_L : volume leftBand = 1 := by simp [leftBand]
lemma vol_R : volume rightBand = 1 := by
  simp [rightBand]; norm_num

lemma interp_L (t : ℝ) : interpolant t leftBand = ENNReal.ofReal (bandWeight t) := by
  have hm : MeasurableSet leftBand := measurableSet_Icc
  simp only [interpolant, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.restrict_apply hm, inter_self, vol_L, smul_eq_mul, mul_one]
  simp [LR_disj]

lemma interp_LR (t : ℝ) : interpolant t (leftBand ∪ rightBand)ᶜ = 0 := by
  have hm : MeasurableSet (leftBand ∪ rightBand)ᶜ :=
    (measurableSet_Icc.union measurableSet_Icc).compl
  simp only [interpolant, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.restrict_apply hm, smul_eq_mul]
  have h1 : (leftBand ∪ rightBand)ᶜ ∩ leftBand = ∅ := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_empty_iff_false, iff_false]; tauto
  have h2 : (leftBand ∪ rightBand)ᶜ ∩ rightBand = ∅ := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_empty_iff_false, iff_false]; tauto
  rw [h1, h2]; simp

lemma part2 : ∀ t, IsProbabilityMeasure (interpolant t) ∧ interpolant t (Icc 0 3)ᶜ = 0 := by
  intro t
  constructor
  · constructor
    simp only [interpolant, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, vol_L, vol_R, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (bw_pos t).le (by linarith [bw_lt_one t])]
    simp
  · have hsub : (Icc (0:ℝ) 3)ᶜ ⊆ (leftBand ∪ rightBand)ᶜ := by
      apply compl_subset_compl.mpr
      intro x hx
      simp only [leftBand, rightBand, mem_union, mem_Icc] at hx ⊢
      rcases hx with h | h <;> constructor <;> linarith [h.1, h.2]
    exact measure_mono_null hsub (interp_LR t)

lemma part3 : ∀ s t, s ≤ t → ENNReal.ofReal (bandWeight s - bandWeight t) ≤
    transportSq (interpolant s) (interpolant t) := by
  intro s t _
  unfold transportSq
  apply le_sInf
  rintro c ⟨π, h1, h2, rfl⟩
  have mL : MeasurableSet leftBand := measurableSet_Icc
  have mR : MeasurableSet rightBand := measurableSet_Icc
  set S : Set (ℝ × ℝ) := Prod.fst ⁻¹' leftBand ∩ Prod.snd ⁻¹' rightBand with hS
  have mS : MeasurableSet S := (measurable_fst mL).inter (measurable_snd mR)
  have e1 : π (Prod.fst ⁻¹' leftBand) = ENNReal.ofReal (bandWeight s) := by
    rw [← interp_L, ← h1, Measure.map_apply measurable_fst mL]
  have e2 : π (Prod.snd ⁻¹' leftBand) = ENNReal.ofReal (bandWeight t) := by
    rw [← interp_L, ← h2, Measure.map_apply measurable_snd mL]
  have e3 : π (Prod.snd ⁻¹' (leftBand ∪ rightBand)ᶜ) = 0 := by
    rw [← interp_LR t, ← h2, Measure.map_apply measurable_snd ((mL.union mR).compl)]
  have hsub : Prod.fst ⁻¹' leftBand ⊆ (S ∪ Prod.snd ⁻¹' leftBand) ∪
      Prod.snd ⁻¹' (leftBand ∪ rightBand)ᶜ := by
    intro z hz
    simp only [hS, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff] at hz ⊢
    tauto
  have hle : ENNReal.ofReal (bandWeight s) ≤ π S + ENNReal.ofReal (bandWeight t) := by
    rw [← e1, ← e2]
    calc π (Prod.fst ⁻¹' leftBand) ≤ π ((S ∪ Prod.snd ⁻¹' leftBand) ∪
          Prod.snd ⁻¹' (leftBand ∪ rightBand)ᶜ) := measure_mono hsub
      _ ≤ π (S ∪ Prod.snd ⁻¹' leftBand) + π (Prod.snd ⁻¹' (leftBand ∪ rightBand)ᶜ) :=
          measure_union_le _ _
      _ ≤ π S + π (Prod.snd ⁻¹' leftBand) := by rw [e3, add_zero]; exact measure_union_le _ _
  have hS1 : π S ≤ ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π := by
    rw [← lintegral_indicator_one mS]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      simp only [hS, mem_inter_iff, mem_preimage, leftBand, rightBand, mem_Icc] at hz
      simp only [Pi.one_apply]
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    · rw [indicator_of_notMem hz]; exact bot_le
  rw [ENNReal.ofReal_sub _ (bw_pos t).le]
  refine le_trans ?_ hS1
  exact tsub_le_iff_right.mpr hle

lemma bw_diff (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (t - s) / 16 ≤ bandWeight s - bandWeight t := by
  unfold bandWeight
  have es := Real.exp_pos s
  have et := Real.exp_pos t
  have h1 : Real.exp s * (1 + (t - s)) ≤ Real.exp t := by
    have := Real.add_one_le_exp (t - s)
    rw [show t = s + (t - s) by ring, Real.exp_add]
    nlinarith
  have hs1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have ht3 : Real.exp t ≤ 3 := by
    have := Real.exp_one_lt_d9
    have := Real.exp_le_exp.mpr ht
    linarith
  have hs3 : Real.exp s ≤ 3 := le_trans (Real.exp_le_exp.mpr hst) ht3
  rw [inv_sub_inv (by positivity) (by positivity)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul hs3 ht3 (by positivity) (by norm_num)]

lemma part4 : ¬ ∃ m : ℝ → ℝ, IntervalIntegrable m volume 0 1 ∧
  ∀ s t, 0 < s → s < t → t < 1 →
    0 ≤ (∫ u in s..t, m u) ∧
    transportSq (interpolant s) (interpolant t) ≤
      ENNReal.ofReal ((∫ u in s..t, m u) ^ 2) := by
  rintro ⟨m, hm, h⟩
  have key : ∀ s t, 0 < s → s < t → t < 1 →
      0 ≤ (∫ u in s..t, m u) ∧ (t - s) / 16 ≤ (∫ u in s..t, m u) ^ 2 := by
    intro s t hs hst ht
    obtain ⟨h0, h1⟩ := h s t hs hst ht
    refine ⟨h0, ?_⟩
    have h2 := (part3 s t hst.le).trans h1
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    exact (bw_diff s t hs.le hst.le ht.le).trans h2
  set I := ∫ u in (1/4 : ℝ)..(3/4), m u with hI
  obtain ⟨n, hn⟩ := exists_nat_gt (32 * I ^ 2 + 1)
  have hn1 : (1 : ℝ) ≤ n := by nlinarith [sq_nonneg I]
  have hnpos : (0 : ℝ) < n := by linarith
  set x : ℕ → ℝ := fun k => 1/4 + k / (2 * n) with hx
  have hxk : ∀ k ≤ n, 1/4 ≤ x k ∧ x k ≤ 3/4 := by
    intro k hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    simp only [hx]
    constructor
    · have : 0 ≤ (k : ℝ) / (2 * n) := by positivity
      linarith
    · have : (k : ℝ) / (2 * n) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  have hstep : ∀ k, x (k+1) - x k = 1 / (2 * n) := by
    intro k; simp only [hx]; push_cast; field_simp; ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := m)
    (a := x) (n := n) (by
      intro k hk
      apply hm.mono_set
      have a1 := hxk k hk.le
      have a2 := hxk (k+1) hk
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      intro y hy
      rw [uIcc_of_le (by linarith [hstep k, (by positivity : (0:ℝ) < 1 / (2 * n))])] at hy
      constructor <;> linarith [hy.1, hy.2])
  have hx0 : x 0 = 1/4 := by simp [hx]
  have hxn : x n = 3/4 := by simp only [hx]; field_simp; ring
  rw [hx0, hxn] at hsum
  set c : ℝ := 1 / (32 * n) with hc
  have hp : ∀ k ∈ Finset.range n, Real.sqrt c ≤ ∫ u in x k..x (k+1), m u := by
    intro k hk
    rw [Finset.mem_range] at hk
    have a1 := hxk k hk.le
    have a2 := hxk (k+1) hk
    have hpos : (0:ℝ) < 1 / (2 * n) := by positivity
    obtain ⟨k0, k1⟩ := key (x k) (x (k+1)) (by linarith) (by linarith [hstep k]) (by linarith)
    rw [hstep k] at k1
    have : c ≤ (∫ u in x k..x (k+1), m u) ^ 2 := by
      rw [hc]; convert k1 using 1; field_simp; ring
    calc Real.sqrt c ≤ Real.sqrt ((∫ u in x k..x (k+1), m u) ^ 2) := Real.sqrt_le_sqrt this
      _ = _ := Real.sqrt_sq k0
  have hge : (n : ℝ) * Real.sqrt c ≤ I := by
    rw [hI, ← hsum]
    have := Finset.sum_le_sum hp
    simpa [Finset.sum_const, Finset.card_range] using this
  have hc0 : 0 ≤ c := by positivity
  have hsq : ((n : ℝ) * Real.sqrt c) ^ 2 = n / 32 := by
    rw [mul_pow, Real.sq_sqrt hc0, hc]; field_simp
  have h0 : 0 ≤ (n : ℝ) * Real.sqrt c := by positivity
  have : (n : ℝ) / 32 ≤ I ^ 2 := by
    rw [← hsq]; exact pow_le_pow_left₀ h0 hge 2
  nlinarith

end W270B

theorem OMA.solution : type_of% @OMA.S_mo_469748.main :=
  ⟨W270B.part1, W270B.part2, W270B.part3, W270B.part4⟩

