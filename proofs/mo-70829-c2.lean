import OMAStatements.S_mo_70829_c2
import Mathlib

namespace ShintaniQuad70829

theorem cone_iff {ε y₁ y₂ : ℝ} (hε : 1 < ε) (h₁ : 0 < y₁) (h₂ : 0 < y₂) :
    (∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ y₁ = a + b * ε ∧ y₂ = a + b * ε⁻¹) ↔
      y₂ ≤ y₁ ∧ y₁ < ε ^ 2 * y₂ := by
  have hε0 : 0 < ε := by linarith
  have hinv : ε⁻¹ < ε := by
    rw [inv_lt_iff_one_lt_mul₀ hε0]; nlinarith
  constructor
  · rintro ⟨a, b, ha, hb, rfl, rfl⟩
    have hx : ε ^ 2 * (a + b * ε⁻¹) = ε ^ 2 * a + b * ε := by
      field_simp
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hinv.le hb
      linarith
    · have hq : 1 < ε ^ 2 := one_lt_pow₀ hε two_ne_zero
      have : a < ε ^ 2 * a := by nlinarith
      rw [hx]; linarith
  · rintro ⟨h, h'⟩
    have hd : 0 < ε ^ 2 - 1 := by nlinarith
    refine ⟨(ε ^ 2 * y₂ - y₁) / (ε ^ 2 - 1), ε * (y₁ - y₂) / (ε ^ 2 - 1),
      div_pos (by linarith) hd, div_nonneg (mul_nonneg hε0.le (by linarith)) hd.le, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring

theorem ineq_iff {c e x₁ x₂ : ℝ} (hc : 0 < c) (he : 0 < e) (h₁ : 0 < x₁) (h₂ : 0 < x₂) :
    (c⁻¹ * x₂ ≤ c * x₁ ∧ c * x₁ < e * (c⁻¹ * x₂)) ↔
      (c ^ 2 / e < x₂ / x₁ ∧ x₂ / x₁ ≤ c ^ 2) := by
  have e1 : c⁻¹ * x₂ ≤ c * x₁ ↔ x₂ / x₁ ≤ c ^ 2 := by
    rw [inv_mul_le_iff₀ hc, div_le_iff₀ h₁]
    constructor <;> intro h <;> nlinarith
  have e2 : c * x₁ < e * (c⁻¹ * x₂) ↔ c ^ 2 / e < x₂ / x₁ := by
    rw [div_lt_div_iff₀ he h₁]
    have : e * (c⁻¹ * x₂) = e * x₂ / c := by field_simp
    rw [this, lt_div_iff₀ hc]
    constructor <;> intro h <;> nlinarith
  rw [e1, e2]; tauto

end ShintaniQuad70829

open ShintaniQuad70829 in
theorem OMA.solution : type_of% @OMA.S_mo_70829_c2.main := by
  intro ε hε x₁ x₂ h₁ h₂
  have hε0 : 0 < ε := by linarith
  have hq : 1 < ε ^ 2 := one_lt_pow₀ hε two_ne_zero
  have hq0 : (0 : ℝ) < ε ^ 2 := by positivity
  have key : ∀ n : ℤ, (∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      ε ^ n * x₁ = a + b * ε ∧ ε ^ (-n) * x₂ = a + b * ε⁻¹) ↔
      ((ε ^ 2) ^ (n - 1) < x₂ / x₁ ∧ x₂ / x₁ ≤ (ε ^ 2) ^ n) := by
    intro n
    have hc : 0 < ε ^ n := zpow_pos hε0 n
    rw [cone_iff hε (by positivity) (by positivity), zpow_neg]
    have hqn : ((ε ^ 2 : ℝ)) ^ n = (ε ^ n) ^ 2 := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    have hqn1 : ((ε ^ 2 : ℝ)) ^ (n - 1) = (ε ^ 2) ^ n / ε ^ 2 := by
      rw [zpow_sub_one₀ hq0.ne', div_eq_mul_inv]
    rw [hqn1, hqn]
    have := ineq_iff (e := ε ^ 2) hc hq0 h₁ h₂
    rw [← this]
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow (x := x₂ / x₁) (by positivity) hq
  refine ⟨m + 1, (key _).2 ⟨by simpa using hm1, hm2⟩, ?_⟩
  intro n hn
  rw [key] at hn
  obtain ⟨hn1, hn2⟩ := hn
  have a1 : n - 1 < m + 1 := (zpow_lt_zpow_iff_right₀ hq).1 (lt_of_lt_of_le hn1 hm2)
  have a2 : m < n := (zpow_lt_zpow_iff_right₀ hq).1 (lt_of_lt_of_le hm1 hn2)
  omega
