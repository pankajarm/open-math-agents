import OMAStatements.S_mo_203943_c2
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_203943_c2.main := by
  intro R _ n I
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  let H : AddSubgroup (∀ M : ModuleCat.{0} R, Ext.{0} M M n) := {
    carrier := {a | ∀ (M N : ModuleCat.{0} R) (f : M ⟶ N),
      (Ext.mk₀ f).comp (a N) (zero_add n) = (a M).comp (Ext.mk₀ f) (add_zero n)}
    zero_mem' := by intro M N f; simp
    add_mem' := by
      intro a b ha hb M N f
      simp only [Pi.add_apply, Ext.comp_add, Ext.add_comp, ha M N f, hb M N f]
    neg_mem' := by
      intro a ha M N f
      simp only [Pi.neg_apply, Ext.comp_neg, Ext.neg_comp, ha M N f] }
  refine ⟨H, fun _ => Iff.rfl, ?_⟩
  have natural (a : ∀ M : ModuleCat.{0} R, Ext.{0} M M n) :
      a ∈ H ↔ ∀ (M N : ModuleCat.{0} R) (f : M ⟶ N),
        I.map f ≫ (a N).hom = (a M).hom ≫ (I ⋙ shiftFunctor _ (n : ℤ)).map f := by
    change (∀ M N f, (Ext.mk₀ f).comp (a N) (zero_add n) =
      (a M).comp (Ext.mk₀ f) (add_zero n)) ↔ _
    simp only [Ext.ext_iff, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp,
      ShiftedHom.comp_mk₀, Functor.comp_map, I]
  let toNat (a : H) : I ⟶ I ⋙ shiftFunctor _ (n : ℤ) := {
    app := fun M => (a.val M).hom
    naturality := (natural a.val).mp a.property }
  let fromNat (u : I ⟶ I ⋙ shiftFunctor _ (n : ℤ)) : H :=
    ⟨fun M => Ext.homEquiv.symm (u.app M), (natural _).mpr (by
      intro M N f
      simpa only [Ext.hom, Equiv.apply_symm_apply] using u.naturality f)⟩
  let e : H ≃+ (I ⟶ I ⋙ shiftFunctor _ (n : ℤ)) := {
    toFun := toNat
    invFun := fromNat
    left_inv := by
      intro a
      apply Subtype.ext
      funext M
      exact Ext.homEquiv.symm_apply_apply (a.val M)
    right_inv := by
      intro u
      apply NatTrans.ext
      funext M
      exact Ext.homEquiv.apply_symm_apply (u.app M)
    map_add' := by
      intro a b
      apply NatTrans.ext
      funext M
      exact Ext.add_hom (a.val M) (b.val M) }
  exact ⟨e, fun _ _ => rfl⟩
