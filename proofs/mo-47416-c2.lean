import OMAStatements.S_mo_47416_c2
open OMA.S_mo_47416_c2

theorem OMA.solution : type_of% @OMA.S_mo_47416_c2.main := by
  intro X M _ _ _ n _ q hq same
  let act : MulAction (Equiv.Perm (Fin n)) (Ordered X n) := {
    smul σ f := ⟨f.val ∘ σ.symm, f.property.comp σ.symm.injective⟩
    one_smul _ := rfl
    mul_smul _ _ _ := rfl }
  let free : IsCancelSMul (Equiv.Perm (Fin n)) (Ordered X n) := {
    right_cancel' σ ρ f e := by
      have h : σ.symm = ρ.symm := by
        apply Equiv.ext
        intro i
        exact f.property (congrArg (fun g : Ordered X n => g.val i) e)
      exact congrArg Equiv.symm h }
  let cc : ContinuousConstSMul (Equiv.Perm (Fin n)) (Ordered X n) := {
    continuous_const_smul σ :=
      (continuous_pi (fun i => (continuous_apply (σ.symm i)).comp
        (continuous_subtype_val : Continuous (fun f : Ordered X n => f.val)))).subtype_mk _ }
  have orbit {f g : Ordered X n} :
      q f = q g ↔ f ∈ MulAction.orbit (Equiv.Perm (Fin n)) g := by
    rw [same]
    constructor
    · intro e
      have matchPt (i : Fin n) : ∃ j, g.val j = f.val i := by
        change f.val i ∈ Set.range g.val
        rw [← e]
        exact ⟨i,rfl⟩
      choose r hr using matchPt
      have ir : Function.Injective r := by
        intro i j h
        apply f.property
        rw [← hr i, ← hr j, h]
      let σ := Equiv.ofBijective r ⟨ir, Finite.injective_iff_surjective.mp ir⟩
      exact ⟨σ.symm, Subtype.ext (funext hr)⟩
    · rintro ⟨σ,rfl⟩
      change Set.range (g.val ∘ σ.symm) = Set.range g.val
      rw [Set.range_comp, σ.symm.surjective.range_eq, Set.image_univ]
  have cover : IsQuotientCoveringMap q (Equiv.Perm (Fin n)) :=
    hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul orbit
  refine ⟨cover.isCoveringMap, ?_⟩
  intro _ f
  let b : q ⁻¹' {q f} := ⟨f,rfl⟩
  refine ⟨cover.fundamentalGroupEquiv b, ?_⟩
  intro γ i
  have he := cover.unop_fundamentalGroupToMulOpposite_smul (e := b) (γ := γ)
  exact (congrArg (fun g : Ordered X n => g.val i) he).symm
