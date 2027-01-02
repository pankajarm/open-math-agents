import OMAStatements.S_mo_271623_c2
import Mathlib

namespace TimesAB
open OMA.S_mo_271623_c2 MeasureTheory

/-- A finite family of points which is `ε`-dense modulo 1 has at least `1/(2ε)` members. -/
lemma cover {ι : Type} (s : Finset ι) (p : ι → UnitAddCircle) (ε : ℝ)
    (h : ∀ x : ℝ, ∃ i ∈ s, ‖(x : UnitAddCircle) - p i‖ ≤ ε) : 1 ≤ (s.card : ℝ) * (2 * ε) := by
  have hε : 0 ≤ ε := by
    obtain ⟨i, _, hi⟩ := h 0
    exact (norm_nonneg _).trans hi
  have h1 : (Set.univ : Set UnitAddCircle) ⊆ ⋃ i ∈ s, Metric.closedBall (p i) ε := by
    intro y _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨i, hi, hx⟩ := h x
    simp only [Set.mem_iUnion]
    exact ⟨i, hi, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx⟩
  have h2 := (measure_mono h1).trans (measure_biUnion_finset_le (μ := volume) s _)
  have h3 : ∀ i ∈ s, volume (Metric.closedBall (p i) ε) ≤ ENNReal.ofReal (2 * ε) := by
    intro i _
    rw [AddCircle.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have h4 := h2.trans (Finset.sum_le_sum h3)
  rw [Finset.sum_const, nsmul_eq_mul, AddCircle.measure_univ] at h4
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

lemma norm_le (x y ε : ℝ) (j : ℤ) (h : |x - (y + j)| ≤ ε) :
    ‖(x : UnitAddCircle) - (y : UnitAddCircle)‖ ≤ ε := by
  have h1 : (x : UnitAddCircle) - (y : UnitAddCircle) = ((x - (y + j) : ℝ) : UnitAddCircle) := by
    have h2 : ((j : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨j, by simp⟩
    rw [AddCircle.coe_sub, AddCircle.coe_add, h2, add_zero]
  rw [h1]
  exact (QuotientAddGroup.norm_mk_le_norm).trans h

lemma part1 (a b m N : ℕ) (ε : ℝ) (h : EpsDense a b m N ε) :
    1 < Real.log N ∧ 1 / (2 * Real.log N ^ 2) ≤ ε := by
  have hL : 1 < Real.log N := by
    obtain ⟨k, _, hk, hk2, _⟩ := h 0
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine ⟨hL, ?_⟩
  let I := Finset.Ioo 0 ⌈Real.log N⌉₊
  have hI : (I.card : ℝ) ≤ Real.log N := by
    have h1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log N)
    have h2 : 1 ≤ ⌈Real.log N⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
    simp only [I, Nat.card_Ioo, Nat.sub_zero]
    rw [Nat.cast_sub h2]
    push_cast
    linarith
  have hc := cover (I ×ˢ I)
    (fun q => (((a : ℝ) ^ q.1 * (b : ℝ) ^ q.2 * m / N : ℝ) : UnitAddCircle)) ε (by
      intro x
      obtain ⟨k, l, hk, hk2, hl, hl2, j, hj⟩ := h x
      refine ⟨(k, l), ?_, norm_le _ _ _ j hj⟩
      simp only [I, Finset.mem_product, Finset.mem_Ioo]
      exact ⟨⟨hk, Nat.lt_ceil.2 hk2⟩, hl, Nat.lt_ceil.2 hl2⟩)
  have hε : 0 ≤ ε := by
    obtain ⟨_, _, _, _, _, _, j, hj⟩ := h 0
    exact (abs_nonneg _).trans hj
  rw [Finset.card_product, Nat.cast_mul] at hc
  have h3 : (I.card : ℝ) * I.card ≤ Real.log N * Real.log N :=
    mul_le_mul hI hI (Nat.cast_nonneg _) (by linarith)
  have h4 : 1 ≤ Real.log N * Real.log N * (2 * ε) :=
    hc.trans (mul_le_mul_of_nonneg_right h3 (by linarith))
  rw [div_le_iff₀ (by positivity)]
  linarith [h4, (by ring : ε * (2 * Real.log N ^ 2) = Real.log N * Real.log N * (2 * ε))]

lemma part2 (a b : ℕ) (κ c : ℝ)
    (h : ∃ᶠ N : ℕ in Filter.atTop, ∃ m : ℕ, EpsDense a b m N (κ * Real.log N ^ (-c))) :
    c ≤ 2 := by
  by_contra hc
  push Not at hc
  have ht : Filter.Tendsto (fun N : ℕ => Real.log N ^ (c - 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, ⟨m, hN⟩, h2⟩ := (h.and_eventually (ht.eventually_gt_atTop (2 * κ))).exists
  obtain ⟨hL, h3⟩ := part1 a b m N _ hN
  have hL0 : 0 < Real.log N := by linarith
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 : Real.log N ^ (-c) * Real.log N ^ (2 : ℕ) * Real.log N ^ (c - 2) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    norm_num
  have h5 : 0 < Real.log N ^ (c - 2) := Real.rpow_pos_of_pos hL0 _
  have h6 := mul_le_mul_of_nonneg_right h3 h5.le
  have h7 : κ * Real.log N ^ (-c) * (2 * Real.log N ^ 2) * Real.log N ^ (c - 2) = 2 * κ := by
    linear_combination (2 * κ) * h4
  rw [h7, one_mul] at h6
  linarith

lemma part3 (a b m N : ℕ) [NeZero N] (u v : (ZMod N)ˣ) (ε : ℝ) (hu : (u : ZMod N) = a)
    (hv : (v : ZMod N) = b) (h : OrbitDense a b m N ε) :
    1 / (2 * (Nat.card (Subgroup.closure ({u, v} : Set (ZMod N)ˣ)) : ℝ)) ≤ ε := by
  classical
  let H := Subgroup.closure ({u, v} : Set (ZMod N)ˣ)
  have : Fintype H := Fintype.ofFinite H
  have hc := cover (Finset.univ : Finset H)
    (fun g => ZMod.toAddCircle (((g : (ZMod N)ˣ) : ZMod N) * (m : ZMod N))) ε (by
      intro x
      obtain ⟨k, l, j, hj⟩ := h x
      refine ⟨⟨u ^ k * v ^ l, H.mul_mem (H.pow_mem (Subgroup.subset_closure (by simp)) _)
        (H.pow_mem (Subgroup.subset_closure (by simp)) _)⟩, Finset.mem_univ _, ?_⟩
      have h1 : (((u ^ k * v ^ l : (ZMod N)ˣ) : ZMod N) * (m : ZMod N)) = ((a ^ k * b ^ l * m : ℕ) : ZMod N) := by
        push_cast
        rw [hu, hv]
      have h2 := norm_le _ _ _ j hj
      change ‖(x : UnitAddCircle) - ZMod.toAddCircle (((u ^ k * v ^ l : (ZMod N)ˣ) : ZMod N) * (m : ZMod N))‖ ≤ ε
      rw [h1, ZMod.toAddCircle_natCast]
      push_cast
      exact h2)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hc
  have hpos : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ (by positivity)]
  linarith [hc, (by ring : ε * (2 * (Nat.card H : ℝ)) = (Nat.card H : ℝ) * (2 * ε))]

end TimesAB

theorem OMA.solution : type_of% @OMA.S_mo_271623_c2.main :=
  ⟨fun a b m N ε h => (TimesAB.part1 a b m N ε h).2, TimesAB.part2,
    fun a b m N _ u v ε hu hv h => TimesAB.part3 a b m N u v ε hu hv h⟩
