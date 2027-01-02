import OMAStatements.S_arxiv_2103_00094_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.Basic

open OMA.S_arxiv_2103_00094_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00094_c2.main := by
  classical
  intro G X K I _ _ _ _ _ α R idα act idR mulR
  constructor
  · intro faithful
    let π : ((X → X) → I → K) →ₗ[K] (I → K) :=
      { toFun := fun F => ∑ g, R g (F (α g))
        map_add' := by
          intro F H
          simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := by
          intro t F
          simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
          generalize (Finset.univ : Finset G) = S
          induction S using Finset.induction_on with
          | empty => simp
          | insert x S h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ih, smul_add] }
    refine ⟨π, ?_, ?_⟩
    · intro y
      let F := fun u => if u = α 1 then y else 0
      refine ⟨F, ?_⟩
      change (∑ g, R g (F (α g))) = y
      rw [Finset.sum_eq_single 1]
      · simp [F,idR]
      · intro g _ h
        simp [F, show α g ≠ α 1 from fun e => h (faithful e)]
      · simp
    · intro g F
      change (∑ h, R h (F (α g⁻¹ ∘ α h))) = R g (∑ h, R h (F (α h)))
      rw [map_sum]
      let e : G ≃ G := ⟨fun h => g⁻¹*h, fun h => g*h, fun h => mul_inv_cancel_left g h, fun h => inv_mul_cancel_left g h⟩
      refine Fintype.sum_equiv e _ _ ?_
      intro h
      change R h (F (α g⁻¹ ∘ α h)) = R g (R (g⁻¹*h) (F (α (g⁻¹*h))))
      rw [← mulR, mul_inv_cancel_left, act]
  · rintro ⟨π,surj,eq⟩ faithful g h e
    have inv : α g⁻¹ = α h⁻¹ := by
      funext x
      calc
        α g⁻¹ x = α g⁻¹ (α h (α h⁻¹ x)) := by
          change α g⁻¹ x = α g⁻¹ ((α h ∘ α h⁻¹) x)
          rw [← act, mul_inv_cancel, idα]; rfl
        _ = α h⁻¹ x := by
          rw [← e]
          change (α g⁻¹ ∘ α g) (α h⁻¹ x) = _
          rw [← act, inv_mul_cancel, idα]; rfl
    apply faithful
    apply LinearMap.ext
    intro y
    obtain ⟨F,rfl⟩ := surj y
    rw [← eq, ← eq h, inv]
