import OMAStatements.S_arxiv_2007_06527_c2
import Mathlib

namespace BiharmWork

open OMA.S_arxiv_2007_06527_c2

lemma normSqA_eq (p q : ℕ) (r₁ r₂ : ℝ) (h1 : 0 < r₁) (h2 : 0 < r₂) :
    normSqA p q r₁ r₂ * (r₁ ^ 2 * r₂ ^ 2) = p * (r₂ ^ 2) ^ 2 + q * (r₁ ^ 2) ^ 2 := by
  unfold normSqA
  field_simp

lemma mean_eq (p q : ℕ) (r₁ r₂ : ℝ) (h1 : 0 < r₁) (h2 : 0 < r₂) (hp : 1 ≤ p) :
    meanCurv p q r₁ r₂ = (q * r₁ ^ 2 - p * r₂ ^ 2) / (r₁ * r₂ * (p + q)) := by
  have hpq : (0 : ℝ) < p + q := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    positivity
  unfold meanCurv
  field_simp
  ring

end BiharmWork

open OMA.S_arxiv_2007_06527_c2 BiharmWork in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_06527_c2.main := by
  intro p q hp hq r₁ r₂ h1 h2 hs
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpq : (0 : ℝ) < p + q := by linarith
  have hprod : 0 < r₁ * r₂ * (p + q) := by positivity
  have hst : 0 < r₁ ^ 2 * r₂ ^ 2 := by positivity
  have hN := normSqA_eq p q r₁ r₂ h1 h2
  have hM := mean_eq p q r₁ r₂ h1 h2 hp
  -- the key factorisation with s = r₁², t = r₂², s + t = 1
  have key : (normSqA p q r₁ r₂ - (p + q)) * (r₁ ^ 2 * r₂ ^ 2) =
      (p * r₂ ^ 2 - q * r₁ ^ 2) * (r₂ ^ 2 - r₁ ^ 2) := by
    linear_combination hN
  have meanne : meanCurv p q r₁ r₂ ≠ 0 ↔ q * r₁ ^ 2 - p * r₂ ^ 2 ≠ 0 := by
    rw [hM, div_ne_zero_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hprod.ne'⟩⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hA, hH⟩
    rw [meanne] at hH
    have h0 : (p * r₂ ^ 2 - q * r₁ ^ 2) * (r₂ ^ 2 - r₁ ^ 2) = 0 := by
      rw [← key, hA, sub_self, zero_mul]
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (by linarith) hH
    · have ha : r₁ ^ 2 = 1 / 2 := by linarith
      have hb : r₂ ^ 2 = 1 / 2 := by linarith
      refine ⟨ha, hb, ?_⟩
      rintro rfl
      apply hH
      rw [ha, hb]; ring
  · rintro ⟨ha, hb, hne⟩
    refine ⟨?_, ?_⟩
    · have h0 : (normSqA p q r₁ r₂ - (p + q)) * (r₁ ^ 2 * r₂ ^ 2) = 0 := by
        rw [key, ha, hb]; ring
      rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · exact absurd h hst.ne'
    · rw [meanne, ha, hb]
      intro h
      apply hne
      have : (q : ℝ) = p := by linarith
      exact_mod_cast this.symm
  · intro ha hb
    rw [hM, ha, hb]
    have hr : r₁ * r₂ = 1 / 2 := by
      have : (r₁ * r₂) ^ 2 = (1 / 2) ^ 2 := by rw [mul_pow, ha, hb]; norm_num
      have hp' : 0 < r₁ * r₂ := by positivity
      nlinarith [sq_nonneg (r₁ * r₂ - 1 / 2), sq_nonneg (r₁ * r₂ + 1 / 2)]
    rw [hr]
    field_simp
