import OMAStatements.S_mo_324359
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w3F

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def kerEquiv (A B : V →ₗ[ℂ] V) :
    LinearMap.ker (A.prodMap B) ≃ₗ[ℂ] LinearMap.ker A × LinearMap.ker B where
  toFun x := (⟨x.1.1, by
      have h := x.2
      rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at h
      exact h.1⟩, ⟨x.1.2, by
      have h := x.2
      rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at h
      exact h.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), by
      rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero]
      exact ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def qmap (A B : V →ₗ[ℂ] V) :
    (V × V) →ₗ[ℂ] (V ⧸ LinearMap.range A) × (V ⧸ LinearMap.range B) :=
  ((LinearMap.range A).mkQ.comp (LinearMap.fst ℂ V V)).prod
    ((LinearMap.range B).mkQ.comp (LinearMap.snd ℂ V V))

theorem qmap_surj (A B : V →ₗ[ℂ] V) : Function.Surjective (qmap A B) := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
  exact ⟨(x, y), rfl⟩

theorem qmap_ker (A B : V →ₗ[ℂ] V) :
    LinearMap.ker (qmap A B) = LinearMap.range (A.prodMap B) := by
  ext x
  simp [qmap, LinearMap.range_prodMap, Submodule.mem_prod, Submodule.Quotient.mk_eq_zero]

noncomputable def quotEquiv (A B : V →ₗ[ℂ] V) :
    ((V × V) ⧸ LinearMap.range (A.prodMap B)) ≃ₗ[ℂ]
      (V ⧸ LinearMap.range A) × (V ⧸ LinearMap.range B) :=
  (Submodule.quotEquivOfEq _ _ (qmap_ker A B).symm).trans
    ((qmap A B).quotKerEquivOfSurjective (qmap_surj A B))

end OMA.X200w3F

theorem OMA.solution : type_of% @OMA.S_mo_324359.main := by
  intro V _ _ A B h1 h2 h3 h4
  refine ⟨⟨OMA.X200w3F.kerEquiv A B⟩, ⟨OMA.X200w3F.quotEquiv A B⟩, ?_⟩
  unfold OMA.S_mo_324359.fredholmIndex
  rw [(OMA.X200w3F.kerEquiv A B).finrank_eq, (OMA.X200w3F.quotEquiv A B).finrank_eq,
    Module.finrank_prod, Module.finrank_prod]
  push_cast
  ring
