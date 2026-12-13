import OMAStatements.S_mo_180750
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_180750

theorem sum_eq_norm_sq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (u : OrthonormalBasis (Fin d) ℂ V) (φ : V →ₗ[ℂ] ℂ) :
    ∃ a : V, ∀ v : OrthonormalBasis (Fin d) ℂ V, ∑ i : Fin d, ‖φ (v i)‖ ^ 2 = ‖a‖ ^ 2 := by
  have : FiniteDimensional ℂ V := u.toBasis.finiteDimensional_of_finite
  let ψ : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap φ
  refine ⟨(InnerProductSpace.toDual ℂ V).symm ψ, fun v => ?_⟩
  rw [← v.sum_sq_norm_inner_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

end OMA.S_mo_180750

theorem OMA.solution : type_of% @OMA.S_mo_180750.main := by
  intro V _ _ d u w φ
  obtain ⟨a, ha⟩ := OMA.S_mo_180750.sum_eq_norm_sq u φ
  rw [ha u, ha w]
