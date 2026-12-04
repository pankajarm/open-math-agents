import OMAStatements.S_arxiv_2111_04705
import Mathlib

namespace OMA.W201.Arx

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2111_04705

theorem key {n₁ n₂ d : ℕ} {Ω : Type*}
    (score : GridIndex n₁ n₂ → Fin d → ℝ) (assignment : Ω → Equiv.Perm (GridIndex n₁ n₂))
    (h1 : 0 < n₁) (h2 : 0 < n₂) :
    groupDifference score assignment =
      fun ω k => (((n₁ : ℝ) + n₂) / n₂) * pooledContrast score assignment ω k := by
  funext ω k
  have hT : (∑ i, score i k) = (∑ i : Fin n₁, score (assignment ω (Sum.inl i)) k) +
      (∑ i : Fin n₂, score (assignment ω (Sum.inr i)) k) := by
    rw [← Fintype.sum_sum_type (fun i => score (assignment ω i) k)]
    exact (Equiv.sum_comp (assignment ω) (fun i => score i k)).symm
  unfold groupDifference pooledContrast
  rw [hT]
  have a1 : (0 : ℝ) < n₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < n₂ := by exact_mod_cast h2
  field_simp
  ring

end OMA.W201.Arx

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2111_04705 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04705.main := by
  intro n₁ n₂ d Ω _ μ _ score assignment h1 h2 hdet ω
  set c : ℝ := ((n₁ : ℝ) + n₂) / n₂ with hc
  have a1 : (0 : ℝ) < n₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < n₂ := by exact_mod_cast h2
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  have hk := OMA.W201.Arx.key score assignment h1 h2
  rw [← hc] at hk
  set D2 := pooledContrast score assignment
  have hcov : scoreCovariance μ (groupDifference score assignment) =
      (c ^ 2) • scoreCovariance μ D2 := by
    rw [hk]
    funext i j
    simp only [scoreCovariance, Matrix.smul_apply, smul_eq_mul]
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  rw [hcov] at hdet
  have hdet2 : IsUnit (scoreCovariance μ D2).det := by
    rw [Matrix.det_smul] at hdet
    rw [isUnit_iff_ne_zero] at hdet ⊢
    intro h0
    exact hdet (by rw [h0, mul_zero])
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  unfold statistic
  rw [hcov]
  have hinv : ((c ^ 2) • scoreCovariance μ D2)⁻¹ = (c ^ 2)⁻¹ • (scoreCovariance μ D2)⁻¹ := by
    have := Matrix.inv_smul' (A := scoreCovariance μ D2) (k := Units.mk0 (c ^ 2) hc2) hdet2
    rw [Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at this
    exact this
  rw [hinv, hk]
  have hv : (fun k => c * D2 ω k) = c • D2 ω := by funext k; simp
  simp only [hv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  field_simp
