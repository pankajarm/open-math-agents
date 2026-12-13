import OMAStatements.S_mo_333071
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_333071.dirac_key (α β : ℝ) (m n : ℤ) :
    OMA.S_mo_333071.diracEig α β m n = 0 ↔ (m : ℝ) + α = 0 ∧ (n : ℝ) + β = 0 := by
  unfold OMA.S_mo_333071.diracEig
  rw [mul_eq_zero]
  have h0 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simp only [h0, false_or, Complex.ext_iff]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_333071.main := by
  intro α β hα hβ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨m, n, h⟩
    rw [OMA.S_mo_333071.dirac_key] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · rcases hα with hα | hα
      · exact hα
      · exfalso
        subst hα
        have : (2 * m + 1 : ℝ) = 0 := by linarith
        have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast this
        omega
    · rcases hβ with hβ | hβ
      · exact hβ
      · exfalso
        subst hβ
        have : (2 * n + 1 : ℝ) = 0 := by linarith
        have h3 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast this
        omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, 0, by rw [OMA.S_mo_333071.dirac_key]; simp⟩
  · intro m n
    rw [OMA.S_mo_333071.dirac_key]
    simp
