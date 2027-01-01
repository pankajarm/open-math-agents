import OMAStatements.S_mo_361945_c2
import Mathlib

namespace TanC2
open Filter MeasureTheory Real Set OMA.S_mo_361945_c2

lemma tan_bound (y N : ℝ) (hN : 0 < N)
    (h : ∀ k : ℤ, 0 < (k + 1 / 2) * π - y → 2 / N ≤ (k + 1 / 2) * π - y) :
    tan y ≤ π / 4 * N := by
  have hpi := Real.pi_pos
  let k : ℤ := round (y / π - 1 / 2)
  obtain ⟨w, hw⟩ : ∃ w, w = (k + 1 / 2) * π - y := ⟨_, rfl⟩
  have hz : |w| ≤ π / 2 := by
    have h1 := abs_sub_round (y / π - 1 / 2)
    have h2 : w = -((y / π - 1 / 2 - (round (y / π - 1 / 2) : ℤ)) * π) := by
      rw [hw]; simp only [k]; field_simp; ring
    rw [h2, abs_neg, abs_mul, abs_of_pos hpi]
    nlinarith
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have ht : tan y = cos w / sin w := by
    have h1 : y = (π / 2 - w) + k * π := by rw [hw]; ring
    rw [h1, Real.tan_add_int_mul_pi, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub,
      Real.cos_pi_div_two_sub]
  have hc : 0 ≤ cos w := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hz2
  rw [ht]
  rcases le_or_gt w 0 with h0 | h0
  · have hs : sin w ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 (by linarith)
    exact (div_nonpos_of_nonneg_of_nonpos hc hs).trans (by positivity)
  · have h1 : 2 / N ≤ w := by rw [hw] at h0 ⊢; exact h k h0
    have h2 : 2 / π * (2 / N) ≤ sin w :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (Real.mul_le_sin h0.le hz2)
    have hpos : 0 < 2 / π * (2 / N) := by positivity
    rw [div_le_iff₀ (hpos.trans_le h2)]
    calc cos w ≤ 1 := Real.cos_le_one w
      _ = π / 4 * N * (2 / π * (2 / N)) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma conv_of_far (θ : ℝ) (h : ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
    0 < (k + 1 / 2) * π - θ * n.factorial →
      2 / (n.factorial : ℝ) ≤ (k + 1 / 2) * π - θ * n.factorial) (x : ℝ) (hx : 1 < x) :
    Conv θ x := by
  have hx0 : 0 < x := by linarith
  have hc : 0 < 1 - π / 4 := by linarith [Real.pi_lt_four]
  have hr : x ^ (-(1 - π / 4)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)
  have hg := summable_geometric_of_lt_one (Real.rpow_nonneg hx0.le (-(1 - π / 4))) hr
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [h] with n hn
  have hN : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h1 := tan_bound _ _ hN hn
  have h2 : (n : ℝ) ≤ n.factorial := by exact_mod_cast n.self_le_factorial
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  refine Real.rpow_le_rpow_of_exponent_le hx.le ?_
  nlinarith

lemma tan_big (y N : ℝ) (hN : 1 ≤ N) (k : ℤ) (h0 : 0 < (k + 1 / 2) * π - y)
    (h1 : (k + 1 / 2) * π - y ≤ 1 / (N + 1)) : N ≤ tan y := by
  set δ := (k + 1 / 2) * π - y with hδ
  have hy : tan y = (tan δ)⁻¹ := by
    rw [← Real.tan_pi_div_two_sub, show y = (π / 2 - δ) + k * π by rw [hδ]; ring,
      Real.tan_add_int_mul_pi]
  have hδ1 : δ ≤ 1 / 2 := h1.trans (by
    apply one_div_le_one_div_of_le <;> linarith)
  have hδN : δ * (N + 1) ≤ 1 := by
    rwa [le_div_iff₀ (by linarith)] at h1
  have hcos : 1 - δ ≤ cos δ := by
    have := Real.one_sub_sq_div_two_le_cos (x := δ)
    nlinarith
  have hsin : sin δ ≤ δ := Real.sin_le h0.le
  have hs : 0 < sin δ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])
  rw [hy, Real.tan_eq_sin_div_cos, inv_div, le_div_iff₀ hs]
  nlinarith

instance : Fact (0 < π) := ⟨Real.pi_pos⟩

/-- Points of the circle `ℝ/πℤ` whose multiple by `N` is within `2/N` of `π/2`. -/
def bad (N : ℕ) : Set (AddCircle π) :=
  (fun t => N • t) ⁻¹' Metric.closedBall ((π / 2 : ℝ) : AddCircle π) (2 / (N : ℝ))

lemma bad_le (N : ℕ) (hN : 0 < N) : volume (bad N) ≤ ENNReal.ofReal (4 * (1 / (N : ℝ))) := by
  have hmp : MeasurePreserving (fun t : AddCircle π => N • t) volume volume := by
    rcases Nat.lt_or_ge 1 N with h | h
    · exact (AddCircle.ergodic_nsmul h).toMeasurePreserving
    · have : N = 1 := le_antisymm h hN
      simp only [this, one_smul]
      exact MeasurePreserving.id _
  rw [bad, hmp.measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    AddCircle.volume_closedBall]
  refine ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (le_of_eq ?_))
  ring

lemma ae_circle : ∀ᵐ t : AddCircle π, ∀ᶠ n : ℕ in atTop, t ∉ bad n.factorial := by
  refine ae_eventually_notMem ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => bad_le _ n.factorial_pos)
  have h1 : Summable fun n : ℕ => 4 * (1 / (n.factorial : ℝ)) := by
    have := (Real.summable_pow_div_factorial 1).mul_left 4
    simpa using this
  exact h1.tsum_ofReal_ne_top

lemma ae_line (Q : AddCircle π → Prop) (h : ∀ᵐ t, Q t) : ∀ᵐ θ : ℝ, Q (θ : AddCircle π) := by
  have hU : (⋃ j : ℤ, Ioc (0 + j • π) (0 + (j + 1) • π)) = univ :=
    iUnion_Ioc_add_zsmul Real.pi_pos 0
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hU, ae_restrict_iUnion_iff]
  intro j
  have h1 := (AddCircle.measurePreserving_mk π (0 + j • π)).quasiMeasurePreserving.ae h
  have h2 : 0 + j • π + π = 0 + (j + 1) • π := by rw [add_smul, one_smul]; ring
  rwa [h2] at h1

lemma circle_norm_le (y : ℝ) : ‖(y : AddCircle π)‖ ≤ |y| := by
  rw [AddCircle.norm_eq' π Real.pi_pos]
  have h := round_le (π⁻¹ * y) 0
  rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos)] at h
  calc π * |π⁻¹ * y - round (π⁻¹ * y)| ≤ π * (π⁻¹ * |y|) :=
        mul_le_mul_of_nonneg_left h Real.pi_pos.le
    _ = |y| := by rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul]

lemma coe_shift (θ : ℝ) (N : ℕ) (k : ℤ) :
    ((θ * N - (k + 1 / 2) * π : ℝ) : AddCircle π) =
      N • (θ : AddCircle π) - ((π / 2 : ℝ) : AddCircle π) := by
  have h3 : θ * N - (k + 1 / 2) * π = (N • θ - π / 2) - k • π := by
    rw [nsmul_eq_mul, zsmul_eq_mul]; ring
  have h4 : ((k • π : ℝ) : AddCircle π) = 0 := by
    rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [h3, AddCircle.coe_sub, AddCircle.coe_sub, h4, AddCircle.coe_nsmul]
  exact sub_zero _

lemma far_of_not_bad (θ : ℝ) (N : ℕ) (hn : (θ : AddCircle π) ∉ bad N) (k : ℤ) :
    2 / (N : ℝ) ≤ |θ * N - (k + 1 / 2) * π| := by
  have h1 : ¬ ‖N • (θ : AddCircle π) - ((π / 2 : ℝ) : AddCircle π)‖ ≤ 2 / (N : ℝ) := by
    intro h
    apply hn
    rw [bad, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    exact h
  rw [← coe_shift θ N k] at h1
  exact (not_le.1 h1).le.trans (circle_norm_le _)

lemma ae_far : ∀ᵐ θ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
    2 / (n.factorial : ℝ) ≤ |θ * n.factorial - (k + 1 / 2) * π| := by
  filter_upwards [ae_line _ ae_circle] with θ hθ
  filter_upwards [hθ] with n hn
  exact far_of_not_bad θ _ hn

end TanC2

open Filter MeasureTheory Real OMA.S_mo_361945_c2 TanC2 in
theorem OMA.solution : type_of% @OMA.S_mo_361945_c2.main := by
  refine ⟨conv_of_far, ?_, ?_⟩
  · intro θ h x hx hconv
    have h0 : Tendsto _ atTop _ := hconv.tendsto_atTop_zero
    have h1 := h0.eventually_lt_const (zero_lt_one' ℝ)
    obtain ⟨n, ⟨k, hk0, hk1⟩, hn⟩ := (h.and_eventually h1).exists
    have hN : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
    have h2 := tan_big _ _ hN k hk0 hk1
    have h3 : 1 ≤ x ^ (tan (θ * n.factorial) - n.factorial) :=
      Real.one_le_rpow hx (by linarith)
    linarith
  · filter_upwards [ae_far] with θ hθ
    refine conv_of_far θ ?_
    filter_upwards [hθ] with n hn k hk
    have h := hn k
    rwa [abs_sub_comm, abs_of_pos hk] at h
