import OMAStatements.S_mo_35259
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_35259 in
theorem OMA.solution : type_of% @OMA.S_mo_35259.main := by
  intro n w
  have hfin : (Set.range fun σ : Equiv.Perm (Fin n) => w ∘ σ).Finite := Set.finite_range _
  refine ⟨⟨w, subset_convexHull ℝ _ ⟨1, rfl⟩⟩, hfin.isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _,
    ?_, ?_⟩
  · intro τ x hx
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ τ
    have h1 : L x ∈ L '' permutohedron w := ⟨x, hx, rfl⟩
    unfold permutohedron at h1 ⊢
    rw [LinearMap.image_convexHull] at h1
    refine convexHull_mono ?_ h1
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨σ * τ, rfl⟩
  · intro x hx
    have hc : Convex ℝ {x : Fin n → ℝ | ∑ i, x i = ∑ i, w i} := by
      intro y hy z hz a b _ _ hab
      simp only [Set.mem_setOf_eq] at hy hz ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hy, hz]
      rw [← add_mul, hab, one_mul]
    have hsub : (Set.range fun σ : Equiv.Perm (Fin n) => w ∘ σ) ⊆
        {x : Fin n → ℝ | ∑ i, x i = ∑ i, w i} := by
      rintro _ ⟨σ, rfl⟩
      exact Equiv.sum_comp σ w
    exact convexHull_min hsub hc hx
