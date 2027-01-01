import OMAStatements.S_mo_415252_c2
import Mathlib

open Filter Topology MeasureTheory OMA.S_mo_415252_c2

namespace KBFrag

variable {t s : ℝ}

lemma count_small (k : ℕ) {x : ℝ} (hx : x ≤ t) : count t s k x = if x ≤ s then 1 else 0 := by
  cases k with
  | zero => rfl
  | succ k => simp only [count, if_pos hx]

lemma ind_int (a b : ℝ) : IntervalIntegrable (fun x : ℝ => if x ≤ s then (1 : ℝ) else 0) volume a b := by
  apply Antitone.intervalIntegrable
  intro x y hxy
  dsimp only
  split_ifs <;> first | linarith | norm_num

lemma ind_val (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x in (0 : ℝ)..t, (if x ≤ s then (1 : ℝ) else 0) = s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ind_int 0 s) (ind_int s t)]
  have h1 : ∫ x in (0 : ℝ)..s, (if x ≤ s then (1 : ℝ) else 0) = ∫ x in (0 : ℝ)..s, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le hs] at hx
    exact if_pos hx.2
  have h2 : ∫ x in s..t, (if x ≤ s then (1 : ℝ) else 0) = ∫ x in s..t, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le hst] at hx
    exact if_neg (not_le.mpr hx.1)
  rw [h1, h2]; simp

lemma small_int (ht : 0 < t) (k : ℕ) : IntervalIntegrable (count t s k) volume 0 t := by
  refine (ind_int (s := s) 0 t).congr ?_
  intro x hx
  rw [Set.uIoc_of_le ht.le] at hx
  exact (count_small k hx.2).symm

lemma succ_eq (ht : 0 < t) (k : ℕ) (hint : ∀ x, t ≤ x → IntervalIntegrable (count t s k) volume 0 x)
    {x : ℝ} (hx : t < x) : count t s (k + 1) x = 2 / x * ∫ y in (0 : ℝ)..x, count t s k y := by
  have hx0 : x ≠ 0 := (ht.trans hx).ne'
  have i1 : IntervalIntegrable (fun u => count t s k (x * u)) volume 0 1 := by
    have := (hint x hx.le).comp_mul_left (c := x)
    simpa [hx0] using this
  have i2 : IntervalIntegrable (fun u => count t s k (x * (1 - u))) volume 0 1 := by
    have := (i1.comp_sub_left 1).symm
    simpa using this
  have e : count t s (k + 1) x =
      ∫ u in (0 : ℝ)..1, (count t s k (x * u) + count t s k (x * (1 - u))) := by
    simp only [count, if_neg (not_le.mpr hx)]
  rw [e, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_comp_sub_left (fun u => count t s k (x * u)) 1]
  simp only [sub_self, sub_zero]
  rw [intervalIntegral.integral_comp_mul_left _ hx0]
  simp only [mul_zero, mul_one, smul_eq_mul]
  ring

lemma all_int (ht : 0 < t) (k : ℕ) : ∀ x, t ≤ x → IntervalIntegrable (count t s k) volume 0 x := by
  induction k with
  | zero => intro x _; exact ind_int 0 x
  | succ k ih =>
    intro x hx
    refine (small_int ht (k + 1)).trans ?_
    have hc : ContinuousOn (fun y => 2 / y * ∫ z in (0 : ℝ)..y, count t s k z) (Set.uIcc t x) := by
      rw [Set.uIcc_of_le hx]
      refine ContinuousOn.mul (continuousOn_const.div continuousOn_id
        fun y hy => (ht.trans_le hy.1).ne') ?_
      have h0x : (0 : ℝ) ≤ x := ht.le.trans hx
      have hp := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := x) (μ := volume)
        (f := count t s k) (by
          rw [Set.uIcc_of_le h0x]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le h0x).mp (ih x hx))
      rw [Set.uIcc_of_le h0x] at hp
      exact hp.mono (Set.Icc_subset_Icc_left ht.le)
    refine hc.intervalIntegrable.congr ?_
    intro y hy
    rw [Set.uIoc_of_le hx] at hy
    exact (succ_eq ht k ih hy.1).symm

lemma bound (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) (k : ℕ) : ∀ x, t < x →
    |count t s k x - 2 * s * x / t ^ 2| ≤ 2 * s * x ^ 2 / t ^ 3 * (2 / 3) ^ k := by
  induction k with
  | zero =>
    intro x hx
    have hx0 := ht.trans hx
    have : count t s 0 x = 0 := if_neg (not_le.mpr (hst.trans_lt hx))
    rw [this, zero_sub, abs_neg, abs_of_nonneg (by positivity), pow_zero, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 2 * s * x * t ^ 2 * (x - t) := by
      have := sub_nonneg.mpr hx.le; positivity
    nlinarith
  | succ k ih =>
    intro x hx
    have hx0 := ht.trans hx
    have hi := all_int (s := s) ht k
    have htx : IntervalIntegrable (count t s k) volume t x := (small_int ht k).symm.trans (hi x hx.le)
    have hl : IntervalIntegrable (fun y => 2 * s * y / t ^ 2) volume t x :=
      (by fun_prop : Continuous fun y : ℝ => 2 * s * y / t ^ 2).intervalIntegrable _ _
    have h0 : ∫ y in (0 : ℝ)..t, count t s k y = s := by
      refine Eq.trans ?_ (ind_val hs hst)
      apply intervalIntegral.integral_congr_ae
      refine Eventually.of_forall fun y hy => ?_
      rw [Set.uIoc_of_le ht.le] at hy
      exact count_small k hy.2
    have hlin : ∫ y in t..x, 2 * s * y / t ^ 2 = s * (x ^ 2 - t ^ 2) / t ^ 2 := by
      have : (fun y : ℝ => 2 * s * y / t ^ 2) = fun y => (2 * s / t ^ 2) * y := by ext y; ring
      rw [this, intervalIntegral.integral_const_mul, integral_id]; ring
    have key : count t s (k + 1) x - 2 * s * x / t ^ 2 =
        2 / x * ∫ y in t..x, (count t s k y - 2 * s * y / t ^ 2) := by
      rw [succ_eq ht k hi hx, ← intervalIntegral.integral_add_adjacent_intervals (small_int ht k) htx,
        h0, intervalIntegral.integral_sub htx hl, hlin]
      field_simp
      ring
    have hb : ‖∫ y in t..x, (count t s k y - 2 * s * y / t ^ 2)‖ ≤
        ∫ y in t..x, 2 * s * y ^ 2 / t ^ 3 * (2 / 3) ^ k := by
      apply intervalIntegral.norm_integral_le_of_norm_le hx.le
      · exact Eventually.of_forall fun y hy => ih y hy.1
      · exact (by fun_prop : Continuous fun y : ℝ => 2 * s * y ^ 2 / t ^ 3 * (2 / 3) ^ k).intervalIntegrable _ _
    have hq : ∫ y in t..x, 2 * s * y ^ 2 / t ^ 3 * (2 / 3) ^ k =
        2 * s / t ^ 3 * (2 / 3) ^ k * ((x ^ 3 - t ^ 3) / 3) := by
      have : (fun y : ℝ => 2 * s * y ^ 2 / t ^ 3 * (2 / 3) ^ k) =
          fun y => (2 * s / t ^ 3 * (2 / 3) ^ k) * y ^ 2 := by ext y; ring
      rw [this, intervalIntegral.integral_const_mul, integral_pow]; norm_num
    rw [hq, Real.norm_eq_abs] at hb
    rw [key, abs_mul, abs_of_pos (by positivity : 0 < 2 / x)]
    calc 2 / x * |∫ y in t..x, (count t s k y - 2 * s * y / t ^ 2)|
        ≤ 2 / x * (2 * s / t ^ 3 * (2 / 3) ^ k * (x ^ 3 / 3)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 0 < t ^ 3 := by positivity
          linarith
      _ = _ := by rw [pow_succ]; field_simp; try ring

lemma lim (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) {x : ℝ} (hx : t < x) :
    Tendsto (fun k => count t s k x) atTop (𝓝 (2 * s * x / t ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun k : ℕ => 2 * s * x ^ 2 / t ^ 3 * (2 / 3 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)).const_mul (2 * s * x ^ 2 / t ^ 3)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => bound ht hs hst k x hx) h

end KBFrag
open KBFrag

theorem OMA.solution : type_of% @OMA.S_mo_415252_c2.main := by
  refine ⟨fun t s x ht hs hst hx => ⟨fun k => bound ht hs hst k x hx, lim ht hs hst hx⟩, ?_⟩
  intro n i hn hi hin
  have hn0 : 0 < n := by linarith
  have h := lim (t := 2 / n) (s := 2 * i / n ^ 2) (by positivity) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hin)])
    (by rw [div_lt_one hn0]; exact hn : 2 / n < 1)
  have e : 2 * (2 * i / n ^ 2) * 1 / (2 / n) ^ 2 = i := by field_simp
  rwa [e] at h
