import OMAStatements.S_mo_369542_c2
import Mathlib

open CategoryTheory TensorProduct MonoidalCategory

namespace W4hTor

/-- tensoring `R ⊗[A] -` with a module that is flat over `A` is exact -/
private lemma exact_base {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] [Module.Flat A N]
    {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module A X] [Module A Y]
    [Module A Z] (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z) (h : Function.Exact f g) :
    Function.Exact ((f.baseChange R).lTensor N) ((g.baseChange R).lTensor N) := by
  have h1 : Function.Exact (f.lTensor N) (g.lTensor N) := Module.Flat.lTensor_exact N h
  let e (M : Type) [AddCommGroup M] [Module A M] :=
    (AlgebraTensorModule.cancelBaseChange A R R N M).toAddEquiv
  refine (Function.Exact.iff_of_ladder_addEquiv (e X) (e Y) (e Z)
    (f₁₂ := ((f.baseChange R).lTensor N).toAddMonoidHom)
    (f₂₃ := ((g.baseChange R).lTensor N).toAddMonoidHom)
    (g₁₂ := (f.lTensor N).toAddMonoidHom) (g₂₃ := (g.lTensor N).toAddMonoidHom) ?_ ?_).mp h1
  all_goals
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul n y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [tmul_add, map_add, map_add, ha, hb]
      | tmul r y => rfl

private lemma key {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (hf : f.Flat)
    (N : ModuleCat.{0} R) (hN : Module.Flat A ((ModuleCat.restrictScalars f).obj N))
    (E : ModuleCat.{0} A) (n : ℕ) :
    Limits.IsZero (((Tor (ModuleCat.{0} R) (n + 1)).obj N).obj
      ((ModuleCat.extendScalars f).obj E)) := by
  have h1 := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have h2 : Limits.PreservesFiniteColimits (ModuleCat.extendScalars.{0, 0, 0} f) := by
    have := (ModuleCat.extendRestrictScalarsAdj.{0} f).leftAdjoint_preservesColimits
    infer_instance
  have h5 : (ModuleCat.extendScalars.{0, 0, 0} f).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{0} f).left_adjoint_additive
  have h3 : (ModuleCat.extendScalars.{0, 0, 0} f).PreservesHomology :=
    ((Functor.exact_tfae (ModuleCat.extendScalars.{0, 0, 0} f)).out 2 3 :).mpr ⟨h1, h2⟩
  have h4 : (ModuleCat.extendScalars.{0, 0, 0} f).PreservesProjectiveObjects :=
    ⟨fun {X} hX => (ModuleCat.extendRestrictScalarsAdj.{0} f).map_projective X hX⟩
  let P := ProjectiveResolution.of E
  let Q := (ModuleCat.extendScalars.{0, 0, 0} f).mapProjectiveResolution P
  refine Limits.IsZero.of_iso ?_ (Q.isoLeftDerivedObj (tensorLeft N) (n + 1))
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ?_
  refine (HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)).mpr ?_
  have hP := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ n)
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  let := f.toAlgebra
  let : Module A N := Module.compHom N f
  have : IsScalarTower A R N := ⟨fun a r x => by
    change (f a * r) • x = f a • (r • x); rw [mul_smul]⟩
  have : Module.Flat A N := hN
  exact exact_base (R := R) N _ _ hP

private lemma flat_hom {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (i : Algebra A R)
    (h : f.toAlgebra = i) (H : Module.Flat A R) : f.Flat := by
  subst h; exact H

/-- `R ⊗[B] F` as an `A`-module, in the form produced by the change of rings functors -/
private lemma flat_obj {A B R : Type} [CommRing A] [CommRing B] [CommRing R] (f : A →+* R)
    (g : B →+* R) (i : Algebra A R) (j : Algebra B R) (hf : f.toAlgebra = i) (hg : g.toAlgebra = j)
    [SMulCommClass B A R] (F : ModuleCat.{0} B) (H : Module.Flat A (R ⊗[B] F)) :
    Module.Flat A ((ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars g).obj F)) := by
  subst hf hg
  exact H

end W4hTor

open W4hTor OMA.S_mo_369542_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_369542_c2.main := by
  intro k A B _ _ _ _ _ E F i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  let : Algebra B (A ⊗[k] B) := Algebra.TensorProduct.rightAlgebra
  have fl : Module.Flat A (A ⊗[k] B) := inferInstance
  have fr : Module.Flat B (A ⊗[k] B) :=
    Module.Flat.isBaseChange k B A _
      (Algebra.IsPushout.out : IsBaseChange B (IsScalarTower.toAlgHom k A (A ⊗[k] B)).toLinearMap)
  have eA : (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom.toAlgebra =
      (inferInstance : Algebra A (A ⊗[k] B)) := Algebra.algebra_ext _ _ fun _ => rfl
  have eB : (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom.toAlgebra =
      (inferInstance : Algebra B (A ⊗[k] B)) := Algebra.algebra_ext _ _ fun _ => rfl
  let _ : Module k E := Module.compHom E (algebraMap k A)
  let _ : Module k F := Module.compHom F (algebraMap k B)
  have _ : IsScalarTower k A E := ⟨fun c a x => by
    change (c • a) • x = algebraMap k A c • a • x; rw [Algebra.smul_def, mul_smul]⟩
  have _ : IsScalarTower k B F := ⟨fun c a x => by
    change (c • a) • x = algebraMap k B c • a • x; rw [Algebra.smul_def, mul_smul]⟩
  constructor
  · refine key _ (flat_hom _ _ eB fr) _ (flat_obj _ _ _ _ eB eA E ?_) F n
    exact Module.Flat.of_linearEquiv (Algebra.IsPushout.cancelBaseChange k B A (A ⊗[k] B) E)
  · refine key _ (flat_hom _ _ eA fl) _ (flat_obj _ _ _ _ eA eB F ?_) E n
    exact Module.Flat.of_linearEquiv (Algebra.IsPushout.cancelBaseChange k A B (A ⊗[k] B) F)
