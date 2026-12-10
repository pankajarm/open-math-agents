import OMAStatements.S_arxiv_2403_17906
import Mathlib

theorem OMA.spec_scale_2403_17906 (A : Matrix (Fin 2) (Fin 2) ℂ) (u v w μ : ℂ) (h : v - u ≠ 0) :
    OMA.S_arxiv_2403_17906.spectral A 0 1 (w / (v - u)) ((μ - Complex.I * u) / (v - u)) =
      OMA.S_arxiv_2403_17906.spectral A u v w μ / (v - u) ^ 2 := by
  unfold OMA.S_arxiv_2403_17906.spectral
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, Complex.I_ne_zero]
  simp [Matrix.sub_apply, Matrix.smul_apply]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_17906.main := by
  intro A u v huv
  have h : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hc : (v - u)⁻¹ ≠ 0 := inv_ne_zero h
  let φ : (ℂ × ℂ) ≃ᵃ[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.smulOfNeZero ℂ (ℂ × ℂ) (v - u)⁻¹ hc).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℂ (ℂ × ℂ) ((0 : ℂ), -(Complex.I * u) / (v - u)))
  have hφ : ∀ p, φ p = (p.1 / (v - u), (p.2 - Complex.I * u) / (v - u)) := by
    intro p
    simp only [φ, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
      LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply, vadd_eq_add,
      Prod.ext_iff]
    constructor
    · simp [div_eq_inv_mul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
  refine ⟨φ, hφ, ?_⟩
  apply Equiv.bijOn φ.toEquiv
  intro p
  change φ p ∈ _ ↔ _
  rw [hφ]
  change (p.1 / (v - u) ≠ 0 ∧ _ = 0) ↔ (p.1 ≠ 0 ∧ _ = 0)
  rw [OMA.spec_scale_2403_17906 A u v p.1 p.2 h]
  simp [h]
