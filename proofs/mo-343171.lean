import OMAStatements.S_mo_343171
import Mathlib
-- Credit: @pankajarm

open AlgebraicGeometry CategoryTheory FreeAbelianGroup

theorem OMA.S_mo_343171.cls_eq_of_same {S : Scheme.{0}} {X Y : OMA.S_mo_343171.Variety S}
    (h : OMA.S_mo_343171.Same X Y) : OMA.S_mo_343171.cls X = OMA.S_mo_343171.cls Y := by
  unfold OMA.S_mo_343171.cls
  rw [QuotientAddGroup.mk'_eq_mk']
  refine ⟨-(of X - of Y), ?_, by abel⟩
  exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (Or.inl ⟨X, Y, h, rfl⟩))

theorem OMA.S_mo_343171.cls_eq_of_cut {S : Scheme.{0}} {X Y U : OMA.S_mo_343171.Variety S}
    (h : OMA.S_mo_343171.Cut X Y U) :
    OMA.S_mo_343171.cls X = OMA.S_mo_343171.cls Y + OMA.S_mo_343171.cls U := by
  unfold OMA.S_mo_343171.cls
  rw [← map_add, QuotientAddGroup.mk'_eq_mk']
  refine ⟨-(of X - of Y - of U), ?_, by abel⟩
  exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (Or.inr ⟨X, Y, U, h, rfl⟩))

theorem OMA.solution : type_of% @OMA.S_mo_343171.main := by
  intro S
  refine ⟨fun X Y Z U V h1 h2 h3 => ?_, fun A _ μ hs hc => ?_⟩
  · have e1 := OMA.S_mo_343171.cls_eq_of_cut h1
    have e2 := OMA.S_mo_343171.cls_eq_of_cut h2
    have e3 := OMA.S_mo_343171.cls_eq_of_same h3
    rw [e1, e3] at e2
    exact add_right_cancel e2
  · let g : FreeAbelianGroup (OMA.S_mo_343171.Variety S) →+ A := FreeAbelianGroup.lift μ
    have hle : OMA.S_mo_343171.relations S ≤ g.ker := by
      unfold OMA.S_mo_343171.relations
      rw [AddSubgroup.closure_le]
      rintro r (⟨X, Y, h, rfl⟩ | ⟨X, Y, U, h, rfl⟩)
      · simp [g, AddMonoidHom.mem_ker, hs X Y h]
      · simp [g, AddMonoidHom.mem_ker, hc X Y U h]
    refine ⟨QuotientAddGroup.lift _ g hle, fun X => ?_⟩
    simp [OMA.S_mo_343171.cls, g]
