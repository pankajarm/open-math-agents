import OMAStatements.S_mo_359009
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_359009

theorem aux {H K X : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup X] [Module ℝ X]
    (p : H →ₗ[ℝ] K) (fiber : H) (psi : ℝ →ₗ[ℝ] X)
    (h1 : Function.Exact p.dualMap ((Module.Dual.eval ℝ H) fiber))
    (h2 : Function.Exact ((Module.Dual.eval ℝ H) fiber) psi) :
    (fiber = 0 ↔ Function.Surjective p.dualMap) ∧
    (Function.Surjective p.dualMap ↔ psi 1 ≠ 0) ∧
    (fiber = 0 ↔ Function.Injective p) := by
  have hA : fiber = 0 ↔ Function.Surjective p.dualMap := by
    constructor
    · intro hf f
      exact (h1 f).1 (by simp [hf])
    · intro hs
      rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
      intro f
      obtain ⟨g, rfl⟩ := hs f
      have := (h1 (p.dualMap g)).2 ⟨g, rfl⟩
      simpa using this
  have hB : fiber = 0 ↔ psi 1 ≠ 0 := by
    constructor
    · intro hf h0
      obtain ⟨f, hf'⟩ := (h2 1).1 h0
      simp [hf] at hf'
    · intro hp
      by_contra hf
      obtain ⟨f, hf1⟩ : ∃ f : Module.Dual ℝ H, f fiber ≠ 0 := by
        by_contra hc
        simp only [not_exists, not_not] at hc
        exact hf ((Module.forall_dual_apply_eq_zero_iff ℝ fiber).1 hc)
      have h0 : psi (f fiber) = 0 := (h2 (f fiber)).2 ⟨f, rfl⟩
      apply hp
      have : psi 1 = (f fiber)⁻¹ • psi (f fiber) := by
        rw [← map_smul, smul_eq_mul, inv_mul_cancel₀ hf1]
      rw [this, h0, smul_zero]
  refine ⟨hA, hA.symm.trans hB, hA.trans ?_⟩
  exact LinearMap.dualMap_surjective_iff

end OMA.S_mo_359009

theorem OMA.solution : type_of% @OMA.S_mo_359009.main := by
  intro H K X _ _ _ _ _ _ p fiber psi h1 h2
  exact OMA.S_mo_359009.aux p fiber psi h1 h2
