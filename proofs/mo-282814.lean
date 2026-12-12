import OMAStatements.S_mo_282814
import Mathlib
-- Credit: @pankajarm


namespace OMA.S_mo_282814.Aux
open OMA.S_mo_282814

variable {k G Γ : Type u} [CommRing k] [Group G] [Group Γ]

noncomputable def normLin (A : Rep.{u} k G) (b : Representation k Γ A) [Fintype Γ] :
    A →ₗ[k] b.invariants where
  toFun v := ⟨∑ γ : Γ, b γ v, fun γ' => by
    rw [map_sum]
    simp only [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft γ') _ _ (fun _ => rfl)⟩
  map_add' x y := by
    apply Subtype.ext
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    simp [Finset.smul_sum]

theorem normLin_apply (A : Rep.{u} k G) (b : Representation k Γ A) [Fintype Γ] (v : A) :
    (normLin A b v).val = ∑ γ : Γ, b γ v := rfl

end OMA.S_mo_282814.Aux

open OMA.S_mo_282814 OMA.S_mo_282814.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_282814.main := by
  intro k G Γ _ _ _ A a b h _
  have key : ∀ (g : fixedGroup a) (v : A), normLin A b (A.ρ g.1 v) =
      (fixedRep A a b h).ρ g (normLin A b v) := fun g v => by
    apply Subtype.ext
    change ∑ γ : Γ, b γ (A.ρ g.1 v) = A.ρ g.1 (∑ γ : Γ, b γ v)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [h, g.2 γ]
  let L : (Rep.res (fixedGroup a).subtype A).ρ.IntertwiningMap (fixedRep A a b h).ρ :=
    { normLin A b with isIntertwining' := fun g => LinearMap.ext fun v => key g v }
  refine ⟨CategoryTheory.ConcreteCategory.ofHom (C := Rep k (fixedGroup a)) L, fun v => rfl, ?_⟩
  exact ⟨fun n => _, fun n => rfl⟩
