import OMAStatements.S_mo_314176_c2
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open NumberField OMA.S_mo_314176_c2

theorem OMA.solution : type_of% @OMA.S_mo_314176_c2.main := by
  intro A _ _ K _ N
  let T : Set {F : IntermediateField ℚ A // FiniteDimensional ℚ F} :=
    {F | haveI : NumberField F := @NumberField.mk _ _ inferInstance F.prop
         |discr F| ≤ (N : ℤ)}
  have ht : T.Finite := finite_of_discr_bdd A N
  let : Finite T := ht
  let B : T → IntermediateField ℚ A := fun t => t.val.val
  have bfin : ∀ t : T, FiniteDimensional ℚ (B t) := fun t => t.val.prop
  let E := K ⊔ ⨆ t : T, B t
  have cover (L : Type) [Field L] [NumberField L] (h : |discr L| ≤ (N : ℤ))
      (f : L →ₐ[ℚ] A) : f.fieldRange ≤ E := by
    let hf : FiniteDimensional ℚ f.fieldRange := f.equivFieldRange.toLinearEquiv.finiteDimensional
    let : NumberField f.fieldRange := @NumberField.mk _ _ inferInstance hf
    have hh : |discr f.fieldRange| ≤ (N : ℤ) := by
      rw [← discr_eq_discr_of_algEquiv L f.equivFieldRange]
      exact h
    let t : T := ⟨⟨f.fieldRange, hf⟩, hh⟩
    exact le_trans (le_iSup B t) le_sup_right
  refine ⟨E, le_sup_left, ?_, ?_, ?_, ?_⟩
  · unfold E
    infer_instance
  · intro L _ _ h f
    let g := (IntermediateField.inclusion (cover L h f)).comp f.equivFieldRange.toAlgHom
    refine ⟨g, rfl, ?_⟩
    intro j hj
    apply AlgHom.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun hj x)
  · intro J hK hJ
    refine sup_le hK (iSup_le ?_)
    intro t
    let : NumberField (B t) := @NumberField.mk _ _ inferInstance (bfin t)
    obtain ⟨g,hg,_⟩ := hJ (B t) t.prop (B t).val
    intro x hx
    have h : (g ⟨x,hx⟩ : A) = x := congrArg (fun u : (B t) →ₐ[ℚ] A => u ⟨x,hx⟩) hg
    exact h ▸ (g ⟨x,hx⟩).prop
  · intro σ hσ
    unfold E
    rw [IntermediateField.map_sup, IntermediateField.map_iSup]
    refine sup_le (le_trans ?_ le_sup_left) (iSup_le ?_)
    · rintro x ⟨y,hy,rfl⟩
      exact (hσ y hy).symm ▸ hy
    · intro t
      let : NumberField (B t) := @NumberField.mk _ _ inferInstance (bfin t)
      rw [← IntermediateField.fieldRange_comp_val]
      exact cover (B t) t.prop (σ.comp (B t).val)
