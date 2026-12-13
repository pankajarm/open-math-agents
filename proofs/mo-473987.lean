import OMAStatements.S_mo_473987
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_473987

theorem x200w6_p1 (X : Type) [TopologicalSpace X] (f : X → OnePoint ℂ)
    (hf : Continuous f)
    (h : interior (closure (f ⁻¹' ({OnePoint.infty} : Set (OnePoint ℂ)))) = ∅) :
    IsOpen (f ⁻¹' Set.range ((↑) : ℂ → OnePoint ℂ)) ∧
      Dense (f ⁻¹' Set.range ((↑) : ℂ → OnePoint ℂ)) := by
  refine ⟨OnePoint.isOpen_range_coe.preimage hf, ?_⟩
  have hc : IsClosed (f ⁻¹' ({OnePoint.infty} : Set (OnePoint ℂ))) :=
    isClosed_singleton.preimage hf
  rw [hc.closure_eq, interior_eq_empty_iff_dense_compl] at h
  have he : (f ⁻¹' ({OnePoint.infty} : Set (OnePoint ℂ)))ᶜ =
      f ⁻¹' Set.range ((↑) : ℂ → OnePoint ℂ) := by
    rw [← Set.preimage_compl, OnePoint.compl_infty]
  rw [← he]
  exact h

theorem x200w6_p2 (X : Type) [TopologicalSpace X] :
    ExtremallyDisconnected X ↔
      ∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → Disjoint (closure U) (closure V) := by
  constructor
  · intro hX U V hU hV hUV
    have h1 : Disjoint (closure U) V := hUV.closure_left hV
    exact h1.closure_right (hX.open_closure U hU)
  · intro H
    refine ⟨fun U hU => ?_⟩
    have hV : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    have hd : Disjoint U (closure U)ᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr subset_closure
    have h2 := H U _ hU hV hd
    have heq : closure U = (closure (closure U)ᶜ)ᶜ := by
      apply Set.Subset.antisymm
      · intro x hx
        exact Set.disjoint_left.mp h2 hx
      · intro x hx
        by_contra hxU
        exact hx (subset_closure hxU)
    rw [heq]
    exact isClosed_closure.isOpen_compl

theorem x200w6_sol : type_of% @main :=
  ⟨fun X _ f hf h => x200w6_p1 X f hf h, fun X _ => x200w6_p2 X⟩

end OMA.S_mo_473987

theorem OMA.solution : type_of% @OMA.S_mo_473987.main := OMA.S_mo_473987.x200w6_sol
