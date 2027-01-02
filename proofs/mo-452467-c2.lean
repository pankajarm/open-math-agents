import OMAStatements.S_mo_452467_c2
import Mathlib

namespace P5_452467

open OMA.S_mo_452467_c2
open MeasureTheory Set intervalIntegral

theorem sup (a b k : ℝ) (hab : a < b) (hk : 0 < k) (u u' u'' : ℝ → ℝ)
    (cu : ContinuousOn u (Icc a b)) (cu' : ContinuousOn u' (Icc a b)) (cu'' : ContinuousOn u'' (Icc a b))
    (du : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x) (du' : ∀ x ∈ Ioo a b, HasDerivAt u' (u'' x) x)
    (ha : u a = 0) (hb : u b = 0) (he : ∀ x ∈ Ioo a b, -u'' x + x ^ 2 * u x = k * u x) :
    ∀ x ∈ Icc a b, u x ^ 2 ≤ √k * ∫ y in a..b, u y ^ 2 := by
  have I : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → ∀ {c d : ℝ}, c ∈ Icc a b → d ∈ Icc a b →
      IntervalIntegrable f volume c d := fun hf c d hc hd =>
    (hf.mono (uIcc_subset_Icc hc hd)).intervalIntegrable
  have ma : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have mb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have e1 : ∫ x in a..b, (u' x * u' x + u x * u'' x) = 0 := by
    have := integral_eq_sub_of_hasDerivAt_of_le hab.le (f := fun x => u x * u' x)
      (f' := fun x => u' x * u' x + u x * u'' x) (cu.mul cu')
      (fun x hx => (du x hx).mul (du' x hx)) (I ((cu'.mul cu').add (cu.mul cu'')) ma mb)
    rw [this, ha, hb]; simp
  have e2 : ∫ x in a..b, u x * u'' x = ∫ x in a..b, (x ^ 2 * u x ^ 2 - k * u x ^ 2) := by
    refine integral_congr_Ioo_of_le hab.le fun x hx => ?_
    have := he x hx
    linear_combination (-u x) * this
  have cu2 : ContinuousOn (fun x => u x ^ 2) (Icc a b) := cu.pow 2
  have cx2 : ContinuousOn (fun x => x ^ 2 * u x ^ 2) (Icc a b) := (continuousOn_id.pow 2).mul cu2
  have cv2 : ContinuousOn (fun x => u' x * u' x) (Icc a b) := cu'.mul cu'
  rw [integral_add (I cv2 ma mb) (I (f := fun x => u x * u'' x) (cu.mul cu'') ma mb), e2,
    integral_sub (I cx2 ma mb) (I (f := fun x => k * u x ^ 2) (cu2.const_smul k) ma mb)] at e1
  have e3 : (0:ℝ) ≤ ∫ x in a..b, x ^ 2 * u x ^ 2 := integral_nonneg hab.le fun x _ => by positivity
  have e4 : (∫ x in a..b, u' x * u' x) ≤ k * ∫ x in a..b, u x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; linarith
  have sk : 0 < √k := Real.sqrt_pos.2 hk
  have sq : √k * √k = k := Real.mul_self_sqrt hk.le
  let G : ℝ → ℝ := fun x => √k * u x ^ 2 + (√k)⁻¹ * (u' x * u' x)
  have cG : ContinuousOn G (Icc a b) := (cu2.const_smul (√k)).add (cv2.const_smul (√k)⁻¹)
  have hG : ∀ x, |2 * (u x * u' x)| ≤ G x := by
    intro x
    have h1 : G x - 2 * (u x * u' x) = (√k)⁻¹ * (√k * u x - u' x) ^ 2 := by
      simp only [G]; field_simp; ring
    have h2 : G x + 2 * (u x * u' x) = (√k)⁻¹ * (√k * u x + u' x) ^ 2 := by
      simp only [G]; field_simp; ring
    have p1 : 0 ≤ (√k)⁻¹ * (√k * u x - u' x) ^ 2 := by positivity
    have p2 : 0 ≤ (√k)⁻¹ * (√k * u x + u' x) ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  have tot : ∫ x in a..b, G x ≤ 2 * (√k * ∫ y in a..b, u y ^ 2) := by
    have : ∫ x in a..b, G x = √k * (∫ x in a..b, u x ^ 2) + (√k)⁻¹ * ∫ x in a..b, u' x * u' x := by
      simp only [G]
      rw [integral_add (I (f := fun x => √k * u x ^ 2) (cu2.const_smul (√k)) ma mb)
        (I (f := fun x => (√k)⁻¹ * (u' x * u' x)) (cv2.const_smul (√k)⁻¹) ma mb),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [this]
    have h := mul_le_mul_of_nonneg_left e4 (inv_nonneg.2 sk.le)
    have h' : (√k)⁻¹ * (k * ∫ x in a..b, u x ^ 2) = √k * ∫ x in a..b, u x ^ 2 := by
      rw [← mul_assoc]; congr 1; field_simp; rw [pow_two, sq]
    linarith
  intro x hx
  have cw : ContinuousOn (fun x => 2 * (u x * u' x)) (Icc a b) := (cu.mul cu').const_smul (2:ℝ)
  have D : ∀ y ∈ Ioo a b, HasDerivAt (fun x => u x ^ 2) (2 * (u y * u' y)) y := fun y hy => by
    have := (du y hy).pow 2
    refine this.congr_deriv ?_
    push_cast; ring
  have f1 : ∫ y in a..x, 2 * (u y * u' y) = u x ^ 2 := by
    rw [integral_eq_sub_of_hasDerivAt_of_le hx.1 (f := fun x => u x ^ 2)
      (cu2.mono (Icc_subset_Icc_right hx.2)) (fun y hy => D y ⟨hy.1, hy.2.trans_le hx.2⟩) (I cw ma hx), ha]
    simp
  have f2 : ∫ y in x..b, 2 * (u y * u' y) = -u x ^ 2 := by
    rw [integral_eq_sub_of_hasDerivAt_of_le hx.2 (f := fun x => u x ^ 2)
      (cu2.mono (Icc_subset_Icc_left hx.1)) (fun y hy => D y ⟨hx.1.trans_lt hy.1, hy.2⟩) (I cw hx mb), hb]
    simp
  have g1 : u x ^ 2 ≤ ∫ y in a..x, G y := by
    rw [← f1]
    exact integral_mono_on hx.1 (I cw ma hx) (I cG ma hx) fun y _ => (le_abs_self _).trans (hG y)
  have g2 : u x ^ 2 ≤ ∫ y in x..b, G y := by
    have : u x ^ 2 = ∫ y in x..b, -(2 * (u y * u' y)) := by
      rw [intervalIntegral.integral_neg, f2, neg_neg]
    rw [this]
    exact integral_mono_on hx.2 (I cw.neg hx mb) (I cG hx mb) fun y _ => (neg_le_abs _).trans (hG y)
  have := integral_add_adjacent_intervals (I cG ma hx) (I cG hx mb)
  linarith

theorem final :
    ∀ (a b k : ℝ), a < b → 0 < k → ∀ u u' u'' : ℝ → ℝ,
      ContinuousOn u (Icc a b) → ContinuousOn u' (Icc a b) → ContinuousOn u'' (Icc a b) →
      (∀ x ∈ Ioo a b, HasDerivAt u (u' x) x) → (∀ x ∈ Ioo a b, HasDerivAt u' (u'' x) x) →
      u a = 0 → u b = 0 → (∀ x ∈ Ioo a b, -u'' x + x ^ 2 * u x = k * u x) →
      (∀ x ∈ Icc a b, |u x| ≤ k ^ (1 / 4 : ℝ) * (∫ y in a..b, u y ^ 2) ^ (1 / 2 : ℝ)) ∧
      ∀ p : ℝ, 2 ≤ p → (∫ y in a..b, |u y| ^ p) ^ (1 / p) ≤
        k ^ (1 / 4 - 1 / (2 * p)) * (∫ y in a..b, u y ^ 2) ^ (1 / 2 : ℝ) := by
  intro a b k hab hk u u' u'' cu cu' cu'' du du' ha hb he
  have S := sup a b k hab hk u u' u'' cu cu' cu'' du du' ha hb he
  set A := ∫ y in a..b, u y ^ 2 with hA
  have A0 : 0 ≤ A := integral_nonneg hab.le fun x _ => by positivity
  have M : ∀ x ∈ Icc a b, |u x| ≤ k ^ (1 / 4 : ℝ) * A ^ (1 / 2 : ℝ) := by
    intro x hx
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (S x hx).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk.le, ← Real.rpow_mul A0,
      Real.sqrt_eq_rpow]
    norm_num
  refine ⟨M, fun p hp => ?_⟩
  have p0 : 0 < p := by linarith
  set B := k ^ (1 / 4 : ℝ) * A ^ (1 / 2 : ℝ) with hB
  have B0 : 0 ≤ B := by positivity
  have cp : ContinuousOn (fun y => |u y| ^ p) (Icc a b) := cu.abs.rpow_const fun _ _ => Or.inr p0.le
  have h1 : ∫ y in a..b, |u y| ^ p ≤ B ^ (p - 2) * A := by
    rw [hA, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on hab.le (cp.intervalIntegrable_of_Icc hab.le)
      (((cu.pow 2).const_smul (B ^ (p - 2))).intervalIntegrable_of_Icc hab.le) fun y hy => ?_
    have : |u y| ^ p = |u y| ^ (p - 2) * u y ^ 2 := by
      rw [← sq_abs (u y), ← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num)]
      congr 1; push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (M y hy) (by linarith)) (sq_nonneg _)
  have h0 : 0 ≤ ∫ y in a..b, |u y| ^ p := integral_nonneg hab.le fun x _ => by positivity
  refine (Real.rpow_le_rpow h0 h1 (by positivity)).trans_eq ?_
  rcases A0.eq_or_lt with h | h
  · rw [← h, mul_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by norm_num), mul_zero]
  · rw [Real.mul_rpow (by positivity) h.le, ← Real.rpow_mul B0, hB,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk.le, ← Real.rpow_mul h.le,
      mul_assoc, ← Real.rpow_add h]
    congr 2
    · field_simp; ring
    · field_simp; ring

end P5_452467

theorem OMA.solution : type_of% @OMA.S_mo_452467_c2.main := P5_452467.final
