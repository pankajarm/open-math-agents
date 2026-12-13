import OMAStatements.S_mo_439591
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_439591.main := by
  intro n p₀ p₁ p θ hp₀ hp₁ hp hθ0 hθ1 hrel f
  set a : Fin n → ℝ := fun i => |f i| with ha_def
  have ha : ∀ i, 0 ≤ a i := fun i => abs_nonneg _
  change (∑ i, a i ^ p) ^ (1 / p) ≤ ((∑ i, a i ^ p₀) ^ (1 / p₀)) ^ (1 - θ) *
    ((∑ i, a i ^ p₁) ^ (1 / p₁)) ^ θ
  set α := (1 - θ) * p / p₀ with hα
  set β := θ * p / p₁ with hβ
  have hα0 : 0 < α := by
    rw [hα]; have : 0 < 1 - θ := by linarith
    positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hαβ : α + β = 1 := by
    rw [hα, hβ]
    have : (1 - θ) * p / p₀ + θ * p / p₁ = p * ((1 - θ) / p₀ + θ / p₁) := by ring
    rw [this, ← hrel]; field_simp
  have hpq : (α⁻¹).HolderConjugate (β⁻¹) := Real.HolderConjugate.inv_inv hα0 hβ0 hαβ
  have h1 : 0 < 1 - θ := by linarith
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun i => a i ^ ((1 - θ) * p)) (g := fun i => a i ^ (θ * p))
    (fun i _ => Real.rpow_nonneg (ha i) _) (fun i _ => Real.rpow_nonneg (ha i) _)
  have e1 : ∀ i, a i ^ ((1 - θ) * p) * a i ^ (θ * p) = a i ^ p := by
    intro i
    rw [← Real.rpow_add' (ha i) (by ring_nf; exact hp.ne')]
    ring_nf
  have e2 : ∀ i, (a i ^ ((1 - θ) * p)) ^ α⁻¹ = a i ^ p₀ := by
    intro i
    rw [← Real.rpow_mul (ha i), hα]
    congr 1
    field_simp
  have e3 : ∀ i, (a i ^ (θ * p)) ^ β⁻¹ = a i ^ p₁ := by
    intro i
    rw [← Real.rpow_mul (ha i), hβ]
    congr 1
    field_simp
  simp only [e1, e2, e3, one_div, inv_inv] at hH
  set A := ∑ i, a i ^ p
  set A0 := ∑ i, a i ^ p₀
  set A1 := ∑ i, a i ^ p₁
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  have hA0 : 0 ≤ A0 := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  have hA1 : 0 ≤ A1 := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  have step := Real.rpow_le_rpow hA hH (show 0 ≤ 1 / p by positivity)
  refine step.trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hA1 _), ← Real.rpow_mul hA0,
    ← Real.rpow_mul hA1, ← Real.rpow_mul hA0, ← Real.rpow_mul hA1, hα, hβ]
  congr 2 <;> field_simp
