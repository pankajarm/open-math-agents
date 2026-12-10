import OMAStatements.S_arxiv_1907_04555
import Mathlib

open MeasureTheory Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04555.main := by
  intro Ω ε u g lam C hlam hC hpsd _hu hg hεg hpo
  have hpt : ∀ x, lam * (g x ⬝ᵥ g x) ≤ g x ⬝ᵥ (ε *ᵥ g x) := by
    intro x
    have h := hpsd.dotProduct_mulVec_nonneg (g x)
    have hs : star (g x) = g x := by
      funext i
      simp
    rw [hs, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h
    linarith
  have hint : lam * (∫ x in Ω, g x ⬝ᵥ g x) ≤ ∫ x in Ω, g x ⬝ᵥ (ε *ᵥ g x) := by
    rw [← integral_const_mul]
    exact integral_mono (hg.const_mul lam) hεg hpt
  have hgn : 0 ≤ ∫ x in Ω, g x ⬝ᵥ g x := by
    apply integral_nonneg
    intro x
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : 0 < 1 + C := by linarith
  have key : (lam / (1 + C)) * ((∫ x in Ω, u x ^ (2 : ℕ)) + (∫ x in Ω, g x ⬝ᵥ g x)) ≤
      lam * (∫ x in Ω, g x ⬝ᵥ g x) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1]
    have : (∫ x in Ω, u x ^ (2 : ℕ)) + (∫ x in Ω, g x ⬝ᵥ g x) ≤ (1 + C) * ∫ x in Ω, g x ⬝ᵥ g x := by
      linarith
    nlinarith
  linarith
