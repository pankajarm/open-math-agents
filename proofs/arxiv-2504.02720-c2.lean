import OMAStatements.S_arxiv_2504_02720_c2
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Group

open OMA.S_arxiv_2504_02720_c2

open MulAction

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_02720_c2.main := by
  classical
  intro H _ _ σ hσ
  have ri : Function.Injective (@RealPoint.val H _ σ hσ) := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    change x = y at h
    subst y
    rfl
  have ii : Function.Injective (@InertiaPoint.val H) := by
    rintro ⟨x⟩ ⟨y⟩ h
    change x = y at h
    subst y
    rfl
  letI := Fintype.ofInjective _ ri
  letI := Fintype.ofInjective _ ii
  have compare (g : H) :
      Fintype.card (fixedBy (RealPoint σ hσ) g) ≤ Fintype.card (fixedBy (InertiaPoint H) g) := by
    cases isEmpty_or_nonempty (fixedBy (RealPoint σ hσ) g) with
    | inl he => exact (Fintype.card_eq_zero).le.trans (Nat.zero_le _)
    | inr he =>
      obtain ⟨x⟩ := he
      have fixed (y : fixedBy (RealPoint σ hσ) g) :
          g * y.val.val * (σ g)⁻¹ = y.val.val :=
        congrArg RealPoint.val (mem_fixedBy.mp y.property)
      let f : fixedBy (RealPoint σ hσ) g → fixedBy (InertiaPoint H) g := fun y =>
        ⟨⟨y.val.val * x.val.val⁻¹⟩, mem_fixedBy.mpr (ii (by
          change g * (y.val.val * x.val.val⁻¹) * g⁻¹ = y.val.val * x.val.val⁻¹
          calc
            _ = (g*y.val.val*(σ g)⁻¹) * (g*x.val.val*(σ g)⁻¹)⁻¹ := by group
            _ = _ := by rw [fixed y,fixed x]))⟩
      apply Fintype.card_le_of_injective f
      intro y z e
      apply Subtype.ext
      apply ri
      exact mul_right_cancel (congrArg (fun w => w.val.val) e)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun g _ => compare g)
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group,
    sum_card_fixedBy_eq_card_orbits_mul_card_group] at sum
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Nat.le_of_mul_le_mul_right sum Fintype.card_pos
