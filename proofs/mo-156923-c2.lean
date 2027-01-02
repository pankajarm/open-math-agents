import OMAStatements.S_mo_156923_c2
open CategoryTheory AlgebraicGeometry PrimeSpectrum OMA.S_mo_156923_c2
open scoped TensorProduct

namespace YoungSheaf
noncomputable section
variable {d : ℕ} {R : CommRingCat.{0}}
  (row col : Fin d → ℕ) {M N : ModuleCat.{0} R}

lemma z_apply {B : Type} [CommRing B] {A : Type} [AddCommGroup A] [Module B A]
    (c : ℤ) (f : A →ₗ[B] A) (x : A) : (c • f) x = c • f x :=
  map_zsmul (LinearMap.applyₗ (R := B) (M₂ := A) x) c f

lemma commute (f : M ⟶ N) (x : TP d M) :
    (tpMap d f).hom (young row col M x) = young row col N ((tpMap d f).hom x) := by
  unfold young
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [z_apply, map_zsmul, z_apply]
  exact congrArg ((Equiv.Perm.sign q : ℤ) • ·)
    (PiTensorProduct.map_reindex (fun _ : Fin d => f.hom) (p * q) x)

def lift (f : M ⟶ N) : schur row col M ⟶ schur row col N :=
  ModuleCat.ofHom (((tpMap d f).hom.comp (incl row col M).hom).codRestrict
    (young row col N).range (by
      rintro ⟨_, x, rfl⟩
      exact ⟨(tpMap d f).hom x, (commute row col f x).symm⟩))

lemma lift_id (M : ModuleCat.{0} R) : lift row col (𝟙 M) = 𝟙 _ := by
  ext x
  change PiTensorProduct.map (fun _ : Fin d => (LinearMap.id : M →ₗ[R] M)) x.val = x.val
  rw [PiTensorProduct.map_id]
  rfl

lemma lift_comp {P : ModuleCat.{0} R} (f : M ⟶ N) (g : N ⟶ P) :
    lift row col (f ≫ g) = lift row col f ≫ lift row col g := by
  ext x
  exact DFunLike.congr_fun
    (PiTensorProduct.map_comp (fun _ : Fin d => g.hom) (fun _ => f.hom)) x.val

abbrev res (a : R) (M : ModuleCat.{0} R) : M →ₗ[R] secs a M :=
  (tilde.toOpen M (basicOpen a)).hom

lemma isLoc (a : R) (M : ModuleCat.{0} R) :
    IsLocalizedModule (.powers a) (res a M) := inferInstance

def transport (a : R) (M N : ModuleCat.{0} R) :=
  IsLocalizedModule.map (.powers a) (res a M) (res a N)

lemma onSecs_eq (a : R) (f : M ⟶ N) :
    onSecs a f = transport a M N f.hom := by
  unfold transport
  apply IsLocalizedModule.ext (.powers a) (res a M) (IsLocalizedModule.map_units (res a N))
  rw [IsLocalizedModule.map_comp]
  exact congrArg ModuleCat.Hom.hom (tilde.toOpen_map_app f (basicOpen a))

lemma local_eq (M : ModuleCat.{0} R) (a : R) :
    localYoung row col M a = transport a (TP d M) (TP d M) (young row col M) := by
  simp only [localYoung, young, map_sum, map_zsmul, onSecs_eq, ModuleCat.hom_ofHom]

lemma image (M : ModuleCat.{0} R) (a : R) :
    ∃ e : secs a (schur row col M) ≃ₗ[R] (localYoung row col M a).range,
      ∀ x, (e x).val = onSecs a (incl row col M) x := by
  let Y := young row col M
  let u := res a (TP d M)
  let v := res a (schur row col M)
  have hu : IsLocalizedModule (.powers a) u := isLoc a (TP d M)
  have hv : IsLocalizedModule (.powers a) v := isLoc a (schur row col M)
  let i := IsLocalizedModule.map (.powers a) v u Y.range.subtype
  let q := IsLocalizedModule.map (.powers a) u v Y.rangeRestrict
  have hi : Function.Injective i :=
    IsLocalizedModule.map_injective (.powers a) v u _ Y.range.injective_subtype
  have hq : Function.Surjective q :=
    IsLocalizedModule.map_surjective (.powers a) u v _ Y.surjective_rangeRestrict
  have hloc : localYoung row col M a = i ∘ₗ q := by
    rw [local_eq]
    exact IsLocalizedModule.map_comp' (.powers a) u v u Y.rangeRestrict Y.range.subtype
  have hr : i.range = (localYoung row col M a).range := by
    rw [hloc, LinearMap.range_comp_of_range_eq_top i (LinearMap.range_eq_top.mpr hq)]
  refine ⟨(LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hr), ?_⟩
  intro x
  rw [onSecs_eq]
  rfl

end
end YoungSheaf

theorem OMA.solution : type_of% @OMA.S_mo_156923_c2.main := by
  intro R d row col
  constructor
  · exact ⟨fun {_ _} f => YoungSheaf.lift row col f, YoungSheaf.lift_id row col,
      fun {_ _ _} f g => YoungSheaf.lift_comp row col f g, fun {_ _} _ => rfl⟩
  · intro M
    refine ⟨inferInstance, ?_, YoungSheaf.image row col M⟩
    intro h
    have : Module.Finite R (TP d M) :=
      inferInstanceAs (Module.Finite R (⨂[R] (_ : Fin d), M))
    exact Module.Finite.range (young row col M)
