import OMAStatements.S_mo_211452
import Mathlib

open CategoryTheory ModuleCat

theorem OMA.solution : type_of% @OMA.S_mo_211452.main := by
  intro A W _ _ j e a b X D he1 hlin hrec n hW N
  classical
  let G := ModuleCat.restrictScalars.{0} j
  have hWp : Module.Projective A (OMA.S_mo_211452.Res A W j) := by
    let i : OMA.S_mo_211452.Res A W j →ₗ[A] A × A × A := e.prod (a.prod b)
    let s : A × A × A →ₗ[A] OMA.S_mo_211452.Res A W j :=
      (LinearMap.toSpanSingleton A _ (show OMA.S_mo_211452.Res A W j from (1 : W))).coprod
        ((LinearMap.toSpanSingleton A _ (show OMA.S_mo_211452.Res A W j from X)).coprod
          (LinearMap.toSpanSingleton A _ (show OMA.S_mo_211452.Res A W j from D)))
    refine Module.Projective.of_split i s (LinearMap.ext fun w => ?_)
    simp only [i, s, LinearMap.comp_apply, LinearMap.prod_apply, Pi.prod, LinearMap.coprod_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.id_apply, ← add_assoc]
    exact hrec w
  have hproj : ∀ P : ModuleCat.{0} W, Projective P → Projective (G.obj P) := by
    intro P hP
    have : Module.Projective W P := (IsProjective.iff_projective (R := W) P).2 hP
    obtain ⟨s, hs⟩ := Module.projective_def'.1 this
    apply (IsProjective.iff_projective (R := A) (G.obj P)).1
    have : Module.Projective A (P →₀ OMA.S_mo_211452.Res A W j) := by
      obtain ⟨u, hu⟩ := Module.projective_lifting_property
        (Finsupp.linearCombination A (id : OMA.S_mo_211452.Res A W j → OMA.S_mo_211452.Res A W j))
        LinearMap.id (fun x => ⟨Finsupp.single x 1, by simp⟩)
      refine Module.Projective.of_split (M := P →₀ (OMA.S_mo_211452.Res A W j →₀ A))
        (Finsupp.mapRange.linearMap u)
        (Finsupp.mapRange.linearMap (Finsupp.linearCombination A
          (id : OMA.S_mo_211452.Res A W j → OMA.S_mo_211452.Res A W j))) ?_
      rw [← Finsupp.mapRange.linearMap_comp, hu, Finsupp.mapRange.linearMap_id]
    let i : G.obj P →ₗ[A] (P →₀ OMA.S_mo_211452.Res A W j) :=
      { toFun := fun p => s (show P from p)
        map_add' := fun x y => s.map_add _ _
        map_smul' := fun r x => s.map_smul (j r) _ }
    let t : (P →₀ OMA.S_mo_211452.Res A W j) →ₗ[A] G.obj P :=
      { toFun := fun f => Finsupp.linearCombination W (id : P → P) f
        map_add' := fun x y => (Finsupp.linearCombination W (id : P → P)).map_add _ _
        map_smul' := fun r x => (Finsupp.linearCombination W (id : P → P)).map_smul (j r) _ }
    refine Module.Projective.of_split i t (LinearMap.ext fun p => ?_)
    exact LinearMap.congr_fun hs p
  have key : ∀ k (M : ModuleCat.{0} W), HasProjectiveDimensionLT M (k+1) →
      HasProjectiveDimensionLT (G.obj M) (k+1) := by
    intro k
    induction k with
    | zero =>
      intro M hM
      have := projective_iff_hasProjectiveDimensionLT_one.2 hM
      exact projective_iff_hasProjectiveDimensionLT_one.1 (hproj M this)
    | succ k ih =>
      intro M hM
      obtain ⟨p⟩ := EnoughProjectives.presentation M
      let S := ShortComplex.mk (Limits.kernel.ι p.f) p.f (Limits.kernel.condition _)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_f_is_kernel _ (Limits.kernelIsKernel _) }
      have h1 : HasProjectiveDimensionLT S.X₁ (k+1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff k p.projective).1 hM
      have hS' : (S.map G).ShortExact := by
        have h1 := (ShortComplex.moduleCat_exact_iff S).1 hS.exact
        have h2 := (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
        have h3 := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
        exact
          { exact := (ShortComplex.moduleCat_exact_iff _).2 h1
            mono_f := (ModuleCat.mono_iff_injective _).2 h2
            epi_g := (ModuleCat.epi_iff_surjective _).2 h3 }
      exact (hS'.hasProjectiveDimensionLT_X₃_iff k (hproj _ p.projective)).2 (ih _ h1)
  let M := (ModuleCat.coextendScalars j).obj N
  have h2 := key n M (hW M)
  let inc : N ⟶ G.obj M := ModuleCat.ofHom (X := N) (Y := G.obj M)
    { toFun := fun x =>
        { toFun := fun w => e w • x
          map_add' := fun u v => by simp [add_smul]
          map_smul' := fun r w => by
            show e (r • (show OMA.S_mo_211452.Res A W j from w)) • x = r • (e w • x)
            rw [map_smul, smul_eq_mul, mul_smul] }
      map_add' := fun x y => by
        refine LinearMap.ext fun w => ?_
        exact smul_add _ _ _
      map_smul' := fun r x => by
        refine LinearMap.ext fun w => ?_
        show e w • r • x = e ((show W from w) * j r) • x
        rw [hlin, mul_smul] }
  let ret : G.obj M ⟶ N := ModuleCat.ofHom (X := G.obj M) (Y := N)
    { toFun := fun f => f.toFun (1 : W)
      map_add' := fun f g => rfl
      map_smul' := fun r f => by
        show f.toFun ((1 : W) * j r) = r • f.toFun (1 : W)
        refine Eq.trans (congrArg f.toFun ?_) (f.map_smul' r (1 : W))
        show (1 : W) * j r = j r * 1
        rw [one_mul, mul_one] }
  have R : Retract N (G.obj M) :=
    { i := inc
      r := ret
      retract := by
        ext x
        show e (1 : W) • x = x
        rw [he1, one_smul] }
  exact R.hasProjectiveDimensionLT (n+1)
