import OMAStatements.S_mo_219450
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_219450

theorem x200w6_tt (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F]
    (u : F →ₗ[R] (F →ₗ[R] R)) : transposeMap R F (transposeMap R F u) = u := by
  ext x y
  rfl

theorem x200w6_T_apply (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F]
    (u : F →ₗ[R] (F →ₗ[R] R)) (x y : F) : transposeMap R F u x y = u y x := rfl

theorem x200w6_sol :
    ∀ (R : Type) [CommRing R] [Invertible (2 : R)]
      (F : Type) [AddCommGroup F] [Module R F],
      (transposeMap R F ∘ₗ transposeMap R F = LinearMap.id) ∧
      IsCompl (symSubmodule R F) (skewSubmodule R F) ∧
      ∀ u : F →ₗ[R] (F →ₗ[R] R),
        (⅟(2 : R) • (u + transposeMap R F u) ∈ symSubmodule R F) ∧
        (⅟(2 : R) • (u - transposeMap R F u) ∈ skewSubmodule R F) ∧
        (⅟(2 : R) • (u + transposeMap R F u) + ⅟(2 : R) • (u - transposeMap R F u) = u) := by
  intro R _ _ F _ _
  have hT := x200w6_tt R F
  have hsym : ∀ u : F →ₗ[R] (F →ₗ[R] R),
      ⅟(2 : R) • (u + transposeMap R F u) ∈ symSubmodule R F := by
    intro u
    show transposeMap R F _ = _
    rw [map_smul, map_add, hT, add_comm]
  have hskew : ∀ u : F →ₗ[R] (F →ₗ[R] R),
      ⅟(2 : R) • (u - transposeMap R F u) ∈ skewSubmodule R F := by
    intro u
    show transposeMap R F _ = _
    ext x y
    simp only [map_smul, map_sub, hT, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, x200w6_T_apply, smul_eq_mul]
    ring
  have hsum : ∀ u : F →ₗ[R] (F →ₗ[R] R),
      ⅟(2 : R) • (u + transposeMap R F u) + ⅟(2 : R) • (u - transposeMap R F u) = u := by
    intro u
    ext x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      x200w6_T_apply, smul_eq_mul]
    linear_combination (u x y) * (invOf_mul_self (2 : R))
  refine ⟨?_, ?_, fun u => ⟨hsym u, hskew u, hsum u⟩⟩
  · ext u x y
    rfl
  · constructor
    · rw [Submodule.disjoint_def]
      intro u h1 h2
      have h1' : transposeMap R F u = u := h1
      have h2' : transposeMap R F u = -u := h2
      have h3 : (2 : R) • u = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1']
        rw [h2']
        ext x y
        simp
      have := congrArg (fun v => ⅟(2 : R) • v) h3
      simpa [smul_smul] using this
    · rw [codisjoint_iff, eq_top_iff]
      intro u _
      rw [← hsum u]
      exact Submodule.add_mem_sup (hsym u) (hskew u)

end OMA.S_mo_219450

theorem OMA.solution : type_of% @OMA.S_mo_219450.main := OMA.S_mo_219450.x200w6_sol
