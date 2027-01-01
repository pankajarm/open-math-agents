import OMAStatements.S_arxiv_2010_06898_c2
import Mathlib

open OMA.S_arxiv_2010_06898_c2

namespace RMPoints

theorem forward (τ : ℝ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h1 : γ ≠ 1) (h2 : γ ≠ -1)
    (hf : Fixes γ τ) :
    ∃ A B C : ℤ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ (A : ℝ) * τ ^ 2 + B * τ + C = 0 := by
  refine ⟨γ.1 1 0, γ.1 1 1 - γ.1 0 0, -γ.1 0 1, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    obtain ⟨hc, hd, hb⟩ := hc
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have hb' : γ.1 0 1 = 0 := by omega
    have hd' : γ.1 1 1 = γ.1 0 0 := by omega
    rw [hb', hc, hd'] at hdet
    have : γ.1 0 0 = 1 ∨ γ.1 0 0 = -1 := by
      have : γ.1 0 0 * γ.1 0 0 = 1 := by linarith
      exact Int.eq_one_or_neg_one_of_mul_eq_one' this |>.elim (fun h => .inl h.1) (fun h => .inr h.1)
    rcases this with h | h
    · apply h1; ext i j; fin_cases i <;> fin_cases j <;> simp [hb', hc, hd', h]
    · apply h2; ext i j; fin_cases i <;> fin_cases j <;> simp [hb', hc, hd', h]
  · unfold Fixes at hf; push_cast; linear_combination -hf

theorem backward (τ : ℝ) (hτ : Irrational τ) (A B C : ℤ) (hne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (hr : (A : ℝ) * τ ^ 2 + B * τ + C = 0) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ ≠ 1 ∧ γ ≠ -1 ∧ Fixes γ τ := by
  have hA : A ≠ 0 := by
    rintro rfl
    by_cases hB : B = 0
    · subst hB
      have : C = 0 := by exact_mod_cast (by simpa using hr : (C : ℝ) = 0)
      omega
    · apply hτ
      refine ⟨(-C : ℚ) / B, ?_⟩
      have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB
      push_cast
      field_simp
      simp only [Int.cast_zero, zero_mul, zero_add] at hr
      linarith
  set D := B ^ 2 - 4 * A * C with hD
  have hsq : (2 * A * τ + B) ^ 2 = (D : ℝ) := by rw [hD]; push_cast; linear_combination 4 * (A : ℝ) * hr
  have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  have hns : ¬ IsSquare D := by
    rintro ⟨s, hs⟩
    have h2 : (2 * A * τ + B - s) * (2 * A * τ + B + s) = 0 := by
      have : (D : ℝ) = s * s := by exact_mod_cast hs
      rw [← sub_eq_zero]
      have e : (2 * A * τ + B - s) * (2 * A * τ + B + s) = (2 * A * τ + B) ^ 2 - s * s := by ring
      rw [e, hsq, this]; ring
    apply hτ
    rcases mul_eq_zero.mp h2 with h | h
    · refine ⟨((s : ℚ) - B) / (2 * A), ?_⟩
      push_cast; field_simp; linarith
    · refine ⟨((-s : ℚ) - B) / (2 * A), ?_⟩
      push_cast; field_simp; linarith
  have hD0 : 0 < D := by
    have h0 : (0 : ℝ) ≤ D := hsq ▸ sq_nonneg _
    have : (0 : ℤ) ≤ D := by exact_mod_cast h0
    rcases this.lt_or_eq with h | h
    · exact h
    · exact absurd ⟨0, by rw [← h]; ring⟩ hns
  obtain ⟨t, u, htu, hu⟩ := Pell.exists_of_not_isSquare hD0 hns
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![t - B * u, -2 * C * u; 2 * A * u, t + B * u]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]; rw [hD] at htu; linear_combination htu
  refine ⟨⟨M, hM⟩, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℤ => g.1 1 0) h
    simp [M] at this
    rcases this with h | h <;> [exact hA h; exact hu h]
  · intro h
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℤ => g.1 1 0) h
    simp [M] at this
    rcases this with h | h <;> [exact hA h; exact hu h]
  · unfold Fixes
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination (-2 * (u : ℝ)) * hr

end RMPoints

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06898_c2.main := by
  intro τ hτ
  constructor
  · rintro ⟨γ, h1, h2, hf⟩; exact RMPoints.forward τ γ h1 h2 hf
  · rintro ⟨A, B, C, hne, hr⟩; exact RMPoints.backward τ hτ A B C hne hr
