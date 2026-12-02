import OMAStatements.S_mo_497414
import Mathlib

theorem OMA.W218.aux497 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 9) :
    Real.sqrt 3 ≤ 1 / a + 1 / b + 1 / c ∧
      (1 / a + 1 / b + 1 / c = Real.sqrt 3 → a ^ 2 + b ^ 2 + c ^ 2 = 9) := by
  have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum : a + b + c ≤ 3 * Real.sqrt 3 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have hpos : 0 < a + b + c := by positivity
  have hharm : 9 / (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
    rw [div_le_iff₀ hpos]
    have e : (1 / a + 1 / b + 1 / c) * (a + b + c)
        = 3 + (a / b + b / a) + (a / c + c / a) + (b / c + c / b) := by
      field_simp; ring
    have t : ∀ x y : ℝ, 0 < x → 0 < y → 2 ≤ x / y + y / x := by
      intro x y hx hy
      have : x / y + y / x - 2 = (x - y) ^ 2 / (x * y) := by field_simp; ring
      have h2 : 0 ≤ (x - y) ^ 2 / (x * y) := by positivity
      linarith
    rw [e]
    linarith [t a b ha hb, t a c ha hc, t b c hb hc]
  have hq : Real.sqrt 3 ≤ 9 / (a + b + c) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  refine ⟨le_trans hq hharm, ?_⟩
  intro heq
  have h1 : 9 / (a + b + c) ≤ Real.sqrt 3 := heq ▸ hharm
  rw [div_le_iff₀ hpos] at h1
  have h2 : 3 * Real.sqrt 3 ≤ a + b + c := by nlinarith
  have h4 : a + b + c = 3 * Real.sqrt 3 := le_antisymm hsum h2
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

theorem OMA.W218.main497 (n : ℕ) (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin (n + 1)))
    (h1 : ‖p₁‖ = 1) (h2 : ‖p₂‖ = 1) (h3 : ‖p₃‖ = 1)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    Real.sqrt 3 ≤ 1 / ‖p₁ - p₂‖ + 1 / ‖p₁ - p₃‖ + 1 / ‖p₂ - p₃‖ ∧
      (1 / ‖p₁ - p₂‖ + 1 / ‖p₁ - p₃‖ + 1 / ‖p₂ - p₃‖ = Real.sqrt 3 ↔ p₁ + p₂ + p₃ = 0) := by
  have ha : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  have hb : 0 < ‖p₁ - p₃‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h13)
  have hc : 0 < ‖p₂ - p₃‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h23)
  have e12 : ‖p₁ - p₂‖ ^ 2 = 2 - 2 * inner ℝ p₁ p₂ := by
    rw [@norm_sub_sq_real, h1, h2]; ring
  have e13 : ‖p₁ - p₃‖ ^ 2 = 2 - 2 * inner ℝ p₁ p₃ := by
    rw [@norm_sub_sq_real, h1, h3]; ring
  have e23 : ‖p₂ - p₃‖ ^ 2 = 2 - 2 * inner ℝ p₂ p₃ := by
    rw [@norm_sub_sq_real, h2, h3]; ring
  have es : ‖p₁ + p₂ + p₃‖ ^ 2
      = 3 + 2 * inner ℝ p₁ p₂ + 2 * inner ℝ p₁ p₃ + 2 * inner ℝ p₂ p₃ := by
    rw [@norm_add_sq_real, @norm_add_sq_real, inner_add_left, h1, h2, h3]; ring
  have hsum : ‖p₁ - p₂‖ ^ 2 + ‖p₁ - p₃‖ ^ 2 + ‖p₂ - p₃‖ ^ 2 = 9 - ‖p₁ + p₂ + p₃‖ ^ 2 := by
    rw [e12, e13, e23, es]; ring
  have hle : ‖p₁ - p₂‖ ^ 2 + ‖p₁ - p₃‖ ^ 2 + ‖p₂ - p₃‖ ^ 2 ≤ 9 := by
    rw [hsum]; nlinarith [sq_nonneg ‖p₁ + p₂ + p₃‖]
  obtain ⟨hA, hB⟩ := OMA.W218.aux497 _ _ _ ha hb hc hle
  refine ⟨hA, ?_, ?_⟩
  · intro heq
    have := hB heq
    rw [hsum] at this
    have h0 : ‖p₁ + p₂ + p₃‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h0)
  · intro h0
    have hp3 : p₃ = -(p₁ + p₂) := eq_neg_of_add_eq_zero_right h0
    have hp2 : p₂ = -(p₁ + p₃) := by rw [hp3]; abel
    have hp1 : p₁ = -(p₂ + p₃) := by rw [hp3]; abel
    have i12 : inner ℝ p₁ p₂ = -1/2 := by
      have : ‖p₃‖ ^ 2 = ‖p₁ + p₂‖ ^ 2 := by rw [hp3, norm_neg]
      rw [@norm_add_sq_real, h1, h2, h3] at this; linarith
    have i13 : inner ℝ p₁ p₃ = -1/2 := by
      have : ‖p₂‖ ^ 2 = ‖p₁ + p₃‖ ^ 2 := by rw [hp2, norm_neg]
      rw [@norm_add_sq_real, h1, h2, h3] at this; linarith
    have i23 : inner ℝ p₂ p₃ = -1/2 := by
      have : ‖p₁‖ ^ 2 = ‖p₂ + p₃‖ ^ 2 := by rw [hp1, norm_neg]
      rw [@norm_add_sq_real, h1, h2, h3] at this; linarith
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsp : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have f : ∀ x : ℝ, 0 < x → x ^ 2 = 3 → x = Real.sqrt 3 := by
      intro x hx hx2
      nlinarith
    rw [f _ ha (by rw [e12, i12]; norm_num), f _ hb (by rw [e13, i13]; norm_num),
      f _ hc (by rw [e23, i23]; norm_num)]
    field_simp
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_497414.main := OMA.W218.main497
