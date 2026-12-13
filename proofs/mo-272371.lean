import OMAStatements.S_mo_272371
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198C

open OnePoint

noncomputable def toOP {X : Type} (C : Set X) (x : X) : OnePoint {x : X // x ∉ C} := by
  classical
  exact if h : x ∈ C then ∞ else ((⟨x, h⟩ : {x : X // x ∉ C}) : OnePoint {x : X // x ∉ C})

theorem toOP_mem {X : Type} (C : Set X) (x : X) (h : x ∈ C) : toOP C x = ∞ := by
  simp [toOP, h]

theorem toOP_not_mem {X : Type} (C : Set X) (x : X) (h : x ∉ C) :
    toOP C x = ((⟨x, h⟩ : {x : X // x ∉ C}) : OnePoint {x : X // x ∉ C}) := by
  simp [toOP, h]

theorem toOP_cont {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (C : Set X)
    (hC : IsClosed C) : Continuous (toOP C) := by
  rw [continuous_def]
  intro s hs
  have hP : IsOpen (((↑) : {x : X // x ∉ C} → OnePoint {x : X // x ∉ C}) ⁻¹' s) := hs.2
  have hU : IsOpen {x : X | x ∉ C} := hC.isOpen_compl
  by_cases hinf : (∞ : OnePoint {x : X // x ∉ C}) ∈ s
  · have hK : IsCompact (((↑) : {x : X // x ∉ C} → OnePoint {x : X // x ∉ C}) ⁻¹' s)ᶜ := hs.1 hinf
    have heq : (toOP C ⁻¹' s)ᶜ = Subtype.val ''
        (((↑) : {x : X // x ∉ C} → OnePoint {x : X // x ∉ C}) ⁻¹' s)ᶜ := by
      ext x
      by_cases hx : x ∈ C
      · simp [toOP_mem C x hx, hinf, hx]
      · simp [toOP_not_mem C x hx, hx]
    rw [← isClosed_compl_iff, heq]
    exact (hK.image continuous_subtype_val).isClosed
  · have heq : toOP C ⁻¹' s = Subtype.val ''
        (((↑) : {x : X // x ∉ C} → OnePoint {x : X // x ∉ C}) ⁻¹' s) := by
      ext x
      by_cases hx : x ∈ C
      · simp [toOP_mem C x hx, hinf, hx]
      · simp [toOP_not_mem C x hx, hx]
    rw [heq]
    exact hU.isOpenMap_subtype_val _ hP

theorem result (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (C : Set X)
    (hC : IsClosed C) (hne : C.Nonempty) :
    Nonempty (OnePoint {x : X // x ∉ C} ≃ₜ Quotient (OMA.S_mo_272371.collapseSetoid C)) := by
  letI : Setoid X := OMA.S_mo_272371.collapseSetoid C
  have : LocallyCompactSpace {x : X // x ∉ C} := hC.isOpen_compl.locallyCompactSpace
  have hresp : ∀ a b : X, a ≈ b → toOP C a = toOP C b := by
    intro a b hab
    rcases hab with rfl | ⟨ha, hb⟩
    · rfl
    · rw [toOP_mem C a ha, toOP_mem C b hb]
  let g : Quotient (OMA.S_mo_272371.collapseSetoid C) → OnePoint {x : X // x ∉ C} :=
    Quotient.lift (toOP C) hresp
  have hg : Continuous g := (toOP_cont C hC).quotient_lift hresp
  have hinj : Function.Injective g := by
    intro p q
    induction p using Quotient.ind
    induction q using Quotient.ind
    rename_i x y
    intro hxy
    change toOP C x = toOP C y at hxy
    apply Quotient.sound
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · exact Or.inr ⟨hx, hy⟩
    · rw [toOP_mem C x hx, toOP_not_mem C y hy] at hxy
      exact absurd hxy.symm (OnePoint.coe_ne_infty _)
    · rw [toOP_not_mem C x hx, toOP_mem C y hy] at hxy
      exact absurd hxy (OnePoint.coe_ne_infty _)
    · rw [toOP_not_mem C x hx, toOP_not_mem C y hy] at hxy
      have := OnePoint.coe_injective hxy
      exact Or.inl (congrArg Subtype.val this)
  have hsurj : Function.Surjective g := by
    intro z
    induction z using OnePoint.rec with
    | infty =>
      obtain ⟨c, hc⟩ := hne
      exact ⟨Quotient.mk _ c, toOP_mem C c hc⟩
    | coe u =>
      exact ⟨Quotient.mk _ u.1, toOP_not_mem C u.1 u.2⟩
  exact ⟨(hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩)).symm⟩

end OMA.X198C

theorem OMA.solution : type_of% @OMA.S_mo_272371.main := by
  intro X _ _ _ C hC hne
  exact OMA.X198C.result X C hC hne
