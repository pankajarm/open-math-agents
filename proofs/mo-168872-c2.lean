import OMAStatements.S_mo_168872_c2
import Mathlib

namespace W10_mo168872

open OMA.S_mo_168872_c2

theorem deriv_W (α β κ σ l₁ l₂ : ℝ) (f₁ f₁' f₁'' f₂ f₂' f₂'' : ℝ → ℝ)
    (h₁ : Solves α β κ σ l₁ f₁ f₁' f₁'') (h₂ : Solves α β κ σ l₂ f₂ f₂' f₂'')
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (W α β κ σ f₁ f₁' f₂ f₂')
        ((l₂ ^ 2 - l₁ ^ 2) * ((β - 2 * α * x) ^ 2 / x) *
          Real.exp (κ * β / σ * x + (-α * κ / σ) * x ^ 2) * f₁ x * f₂ x) x := by
  obtain ⟨d1, d1', e1⟩ := h₁ x hx
  obtain ⟨d2, d2', e2⟩ := h₂ x hx
  have hφ : HasDerivAt (fun t : ℝ => κ * β / σ * t + (-α * κ / σ) * t ^ 2)
      (κ * β / σ * 1 + (-α * κ / σ) * (2 * x)) x := by
    have h1 := (hasDerivAt_id x).const_mul (κ * β / σ)
    have h2 := (hasDerivAt_pow 2 x).const_mul (-α * κ / σ)
    refine (h1.add h2).congr_deriv ?_
    simp
  have hE := hφ.exp
  have hP := (d1'.mul d2).sub (d1.mul d2')
  have hW := hE.mul hP
  unfold W
  refine hW.congr_deriv ?_
  set E := Real.exp (κ * β / σ * x + (-α * κ / σ) * x ^ 2)
  simp only [Pi.mul_apply, Pi.sub_apply]
  linear_combination (E * f₂ x) * e1 - (E * f₁ x) * e2

end W10_mo168872

open OMA.S_mo_168872_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_168872_c2.main := by
  intro α β κ σ l₁ l₂ f₁ f₁' f₁'' f₂ f₂' f₂'' h₁ h₂
  have hd := W10_mo168872.deriv_W α β κ σ l₁ l₂ f₁ f₁' f₁'' f₂ f₂' f₂'' h₁ h₂
  refine ⟨hd, ?_⟩
  intro u v hu huv
  have hsub : Set.uIcc u v ⊆ Set.Ioi 0 := by
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    exact lt_of_lt_of_le hu ht.1
  have hcont : ContinuousOn (fun x : ℝ => ((β - 2 * α * x) ^ 2 / x) *
      Real.exp (κ * β / σ * x + (-α * κ / σ) * x ^ 2) * f₁ x * f₂ x) (Set.uIcc u v) := by
    intro t ht
    have ht0 : 0 < t := hsub ht
    have c1 : ContinuousAt f₁ t := (h₁ t ht0).1.continuousAt
    have c2 : ContinuousAt f₂ t := (h₂ t ht0).1.continuousAt
    have cw : ContinuousAt (fun x : ℝ => (β - 2 * α * x) ^ 2 / x) t :=
      ContinuousAt.div (by fun_prop) continuousAt_id ht0.ne'
    have ce : ContinuousAt (fun x : ℝ =>
        Real.exp (κ * β / σ * x + (-α * κ / σ) * x ^ 2)) t := by fun_prop
    exact (((cw.mul ce).mul c1).mul c2).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul]
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := W α β κ σ f₁ f₁' f₂ f₂')
    (f' := fun x => (l₂ ^ 2 - l₁ ^ 2) * ((β - 2 * α * x) ^ 2 / x) *
          Real.exp (κ * β / σ * x + (-α * κ / σ) * x ^ 2) * f₁ x * f₂ x)
    (fun t ht => hd t (hsub ht))
    ((hcont.const_mul (l₂ ^ 2 - l₁ ^ 2)).intervalIntegrable.congr (by
      intro x _
      simp only; ring))
  rw [← key]
  congr 1
  funext x
  ring
