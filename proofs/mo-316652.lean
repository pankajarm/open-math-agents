import OMAStatements.S_mo_316652
import Mathlib
-- Credit: @pankajarm

namespace OMA.X216w2_316652

theorem part1 (V : Type) [AddCommGroup V] [Module ℂ V] (D γ : V →ₗ[ℂ] V)
    (hD : D.comp γ = -(γ.comp D)) (hγ : γ.comp γ = LinearMap.id)
    (μ : ℂ) (v : V) (hv : v ≠ 0) (hμ : D v = μ • v) : γ v ≠ 0 ∧ D (γ v) = (-μ) • γ v := by
  constructor
  · intro h
    apply hv
    have := LinearMap.congr_fun hγ v
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [← this, h, map_zero]
  · have := LinearMap.congr_fun hD v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at this
    rw [this, hμ, map_smul, neg_smul]

theorem unit_step (A : Type) [Ring A] [Algebra ℂ A] (D γ : A)
    (hD : D * γ = -(γ * D)) (hγ : γ * γ = 1) (μ : ℂ)
    (h : IsUnit (algebraMap ℂ A μ - D)) : IsUnit (algebraMap ℂ A (-μ) - D) := by
  have hg : IsUnit γ := ⟨⟨γ, γ, hγ, hγ⟩, rfl⟩
  have key : γ * (algebraMap ℂ A μ - D) * γ = -(algebraMap ℂ A (-μ) - D) := by
    have h1 : γ * algebraMap ℂ A μ * γ = algebraMap ℂ A μ := by
      rw [← Algebra.commutes, mul_assoc, hγ, mul_one]
    have h2 : γ * D * γ = -D := by
      rw [mul_assoc, hD, mul_neg, ← mul_assoc, hγ, one_mul]
    rw [mul_sub, sub_mul, h1, h2, map_neg]
    abel
  have : IsUnit (-(algebraMap ℂ A (-μ) - D)) := key ▸ (hg.mul h).mul hg
  have h3 := this.neg
  rwa [neg_neg] at h3

theorem part2 (A : Type) [Ring A] [Algebra ℂ A] (D γ : A)
    (hD : D * γ = -(γ * D)) (hγ : γ * γ = 1) (μ : ℂ) :
    μ ∈ spectrum ℂ D ↔ -μ ∈ spectrum ℂ D := by
  simp only [spectrum.mem_iff]
  constructor
  · intro h1 h2
    apply h1
    have := unit_step A D γ hD hγ (-μ) h2
    simpa using this
  · intro h1 h2
    exact h1 (unit_step A D γ hD hγ μ h2)

end OMA.X216w2_316652

theorem OMA.solution : type_of% @OMA.S_mo_316652.main :=
  ⟨fun V _ _ D γ hD hγ μ v hv hμ => OMA.X216w2_316652.part1 V D γ hD hγ μ v hv hμ,
   fun A _ _ D γ hD hγ μ => OMA.X216w2_316652.part2 A D γ hD hγ μ⟩
