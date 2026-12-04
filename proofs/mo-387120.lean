import OMAStatements.S_mo_387120
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_387120.main := by
  intro E F _ _ _ _ _ _ D A C L M hM a b c K κ hK hκ h1 h2
  have hSpos : 0 < 1 / κ + (|a| + |c|) * ‖M‖ ^ 2 + |b| := by positivity
  refine ⟨K / (1 / κ + (|a| + |c|) * ‖M‖ ^ 2 + |b|), div_pos hK hSpos, fun h hh => ?_⟩
  have hE := h2 h hh
  have hL := h1 h hh
  have sym : ⟪M (M (A h)), C h⟫_ℝ = ⟪A h, M (M (C h))⟫_ℝ := by
    have e1 := hM (M (A h)) (C h)
    have e2 := hM (A h) (M (C h))
    simp only [ContinuousLinearMap.coe_coe] at e1 e2
    rw [e1, e2]
  set x := ‖A h‖ with hx
  set y := ‖M (M (C h))‖ with hy
  set n := ‖M‖ with hn
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hn0 : 0 ≤ n := norm_nonneg _
  have t1 : ‖M (A h)‖ ≤ n * x := M.le_opNorm _
  have t2 : ‖M (M (M (C h)))‖ ≤ n * y := M.le_opNorm _
  have t1' : ‖M (A h)‖ ^ 2 ≤ n ^ 2 * x ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) t1 2
  have t2' : ‖M (M (M (C h)))‖ ^ 2 ≤ n ^ 2 * y ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) t2 2
  have cr : |⟪A h, M (M (C h))⟫_ℝ| ≤ x * y := abs_real_inner_le_norm _ _
  have hEdef : OMA.S_mo_387120.energy A C M h = x ^ 2 + y ^ 2 := rfl
  have hmi : OMA.S_mo_387120.modifiedInner A C M a b c h h =
      ‖h‖ ^ 2 + a * ‖M (A h)‖ ^ 2 - b * (2 * ⟪A h, M (M (C h))⟫_ℝ)
        + c * ‖M (M (M (C h)))‖ ^ 2 := by
    unfold OMA.S_mo_387120.modifiedInner
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sym]
    ring
  have ta : a * ‖M (A h)‖ ^ 2 ≤ |a| * (n ^ 2 * x ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)).trans
      (mul_le_mul_of_nonneg_left t1' (abs_nonneg a))
  have tc : c * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * (n ^ 2 * y ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans
      (mul_le_mul_of_nonneg_left t2' (abs_nonneg c))
  have tb : -(b * (2 * ⟪A h, M (M (C h))⟫_ℝ)) ≤ |b| * (x ^ 2 + y ^ 2) := by
    have q1 : -(b * (2 * ⟪A h, M (M (C h))⟫_ℝ)) ≤ |b * (2 * ⟪A h, M (M (C h))⟫_ℝ)| :=
      neg_le_abs _
    rw [abs_mul, abs_mul, abs_two] at q1
    have q2 : 2 * |⟪A h, M (M (C h))⟫_ℝ| ≤ x ^ 2 + y ^ 2 := by
      nlinarith [sq_nonneg (x - y)]
    exact q1.trans (mul_le_mul_of_nonneg_left q2 (abs_nonneg b))
  have th : ‖h‖ ^ 2 ≤ 1 / κ * (x ^ 2 + y ^ 2) := by
    rw [← hEdef, div_mul_eq_mul_div, one_mul, le_div_iff₀ hκ]
    linarith
  have bound : OMA.S_mo_387120.modifiedInner A C M a b c h h ≤
      (1 / κ + (|a| + |c|) * n ^ 2 + |b|) * OMA.S_mo_387120.energy A C M h := by
    rw [hmi, hEdef]
    have z1 : 0 ≤ |a| * (n ^ 2 * y ^ 2) := by positivity
    have z2 : 0 ≤ |c| * (n ^ 2 * x ^ 2) := by positivity
    have : (1 / κ + (|a| + |c|) * n ^ 2 + |b|) * (x ^ 2 + y ^ 2) =
        1 / κ * (x ^ 2 + y ^ 2) + |a| * (n ^ 2 * x ^ 2) + |a| * (n ^ 2 * y ^ 2)
          + |c| * (n ^ 2 * x ^ 2) + |c| * (n ^ 2 * y ^ 2) + |b| * (x ^ 2 + y ^ 2) := by ring
    rw [this]
    linarith
  calc K / (1 / κ + (|a| + |c|) * n ^ 2 + |b|) * OMA.S_mo_387120.modifiedInner A C M a b c h h
      ≤ K / (1 / κ + (|a| + |c|) * n ^ 2 + |b|) *
        ((1 / κ + (|a| + |c|) * n ^ 2 + |b|) * OMA.S_mo_387120.energy A C M h) :=
        mul_le_mul_of_nonneg_left bound (by positivity)
    _ = K * OMA.S_mo_387120.energy A C M h := by field_simp
    _ ≤ _ := hL
