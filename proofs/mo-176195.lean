import OMAStatements.S_mo_176195
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_176195

theorem sol_aux (k G L : Type) [Field k] [Group G] [LieRing L] [LieAlgebra k L]
      (Ad : G → (L →ₗ[k] L))
      (m : Submodule k (L →ₗ[k] L))
      (p : (L →ₗ[k] L) →ₗ[k] (L →ₗ[k] L))
      (φ : G → L)
      (h1 : Ad 1 = LinearMap.id)
      (hmul : ∀ g h : G, Ad (g * h) = Ad g ∘ₗ Ad h)
      (hlie : ∀ g : G, ∀ x y : L, Ad g ⁅x, y⁆ = ⁅Ad g x, Ad g y⁆)
      (hinj : Function.Injective (adMap k L))
      (hpad : ∀ x : L, p (adMap k L x) = adMap k L x)
      (hpm : ∀ T : L →ₗ[k] L, T ∈ m → p T = 0)
      (hsub : ∀ T : L →ₗ[k] L, T - p T ∈ m)
      (hinv : ∀ g : G, ∀ T : L →ₗ[k] L, T ∈ m → Ad g ∘ₗ T ∘ₗ Ad g⁻¹ ∈ m)
      (hφ : ∀ h : G, adMap k L (φ h) = p (Ad h))
      (g h : G) : φ (g * h * g⁻¹) = Ad g (φ h) := by
  apply hinj
  have hAB : ∀ y, Ad g (Ad g⁻¹ y) = y := by
    intro y
    have := congrArg (fun F : L →ₗ[k] L => F y) (hmul g g⁻¹)
    simp only [mul_inv_cancel, h1, LinearMap.id_apply, LinearMap.comp_apply] at this
    exact this.symm
  have hconj : ∀ x : L, Ad g ∘ₗ adMap k L x ∘ₗ Ad g⁻¹ = adMap k L (Ad g x) := by
    intro x
    ext y
    simp only [LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hlie, hAB]
  have hconjAd : Ad (g * h * g⁻¹) = Ad g ∘ₗ Ad h ∘ₗ Ad g⁻¹ := by
    rw [hmul, hmul, LinearMap.comp_assoc]
  have hsplit : Ad h = adMap k L (φ h) + (Ad h - p (Ad h)) := by
    rw [hφ]; abel
  rw [hφ, hconjAd, hsplit, LinearMap.add_comp, LinearMap.comp_add, map_add, hconj, hpad,
    hpm _ (hinv g _ (hsub _)), add_zero]

end OMA.S_mo_176195

theorem OMA.solution : type_of% @OMA.S_mo_176195.main :=
  fun k G L _ _ _ _ Ad m p φ h1 hmul hlie hinj _ hpad hpm hsub hinv hφ g h =>
    OMA.S_mo_176195.sol_aux k G L Ad m p φ h1 hmul hlie hinj hpad hpm hsub hinv hφ g h
