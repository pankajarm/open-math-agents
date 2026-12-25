import OMAStatements.S_mo_407069
import Mathlib

open CategoryTheory Limits Pretriangulated
universe w₁ w₂ w₃ u

namespace OMA_H_S

lemma van {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (a : R) (ha : ¬ IsUnit a)
    (h : Localization (Submonoid.powers a) →ₗ[R] R) (x) : h x = 0 := by
  have key : h x ∈ ⨅ n : ℕ, (Ideal.span {a}) ^ n := by
    rw [Submodule.mem_iInf]
    intro n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hu : IsUnit (algebraMap R (Localization (Submonoid.powers a)) (a ^ n)) :=
      IsLocalization.map_units (M := Submonoid.powers a) _ ⟨a ^ n, n, rfl⟩
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have : x = (a ^ n) • (v * x) := by
      rw [Algebra.smul_def, ← mul_assoc, hv, one_mul]
    rw [this, map_smul]
    exact dvd_mul_right _ _
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (by rwa [Ne, Ideal.span_singleton_eq_top])] at key
  exact key

lemma ret {R : Type u} [CommRing R] (a : R) (X : ModuleCat.{u} R) (i : ModuleCat.of R R ⟶ X)
    (π : X →ₗ[R] Localization (Submonoid.powers a))
    (hπ : ∀ r, π (i.hom r) = algebraMap R _ r) :
    IsSplitMono ((OMA.S_mo_407069.res a).map i) := by
  let S := Submonoid.powers a
  let m1 := (ModuleCat.of R R).localizedModuleMkLinearMap S
  let m2 := X.localizedModuleMkLinearMap S
  have : IsLocalizedModule S m1 := ModuleCat.localizedModule_isLocalizedModule _ _
  have : IsLocalizedModule S m2 := ModuleCat.localizedModule_isLocalizedModule _ _
  let h := IsLocalizedModule.linearEquiv S (Algebra.linearMap R (Localization S)) m1
  let ρ0 : X.localizedModule S →ₗ[R] (ModuleCat.of R R).localizedModule S :=
    IsLocalizedModule.lift S m2 (h.toLinearMap ∘ₗ π) (IsLocalizedModule.map_units m1)
  let ρ := ρ0.extendScalarsOfIsLocalization S (Localization S)
  have key : ModuleCat.localizedModuleMap S i ≫ ModuleCat.ofHom ρ = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.ext S m1 (IsLocalizedModule.map_units m1)
    refine LinearMap.ext_ring ?_
    show ρ0 (IsLocalizedModule.map S m1 m2 i.hom (m1 (1:R))) = m1 (1:R)
    rw [IsLocalizedModule.map_apply]
    have e1 : ρ0 (m2 (i.hom (1:R))) = h (π (i.hom (1:R))) := IsLocalizedModule.lift_apply S m2 _ _ _
    rw [e1, hπ]
    try exact IsLocalizedModule.linearEquiv_apply S (Algebra.linearMap R (Localization S)) m1 1
  exact IsSplitMono.mk' ⟨ModuleCat.ofHom ρ, key⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_407069.main := by
  intro R _ _ _ f g hfg
  constructor
  · intro M N φ hf hg
    have key : ∀ a : R, (OMA.S_mo_407069.res a).map φ = 0 → ∀ x : M, ∃ n : ℕ, a ^ n • φ.hom x = 0 := by
      intro a h x
      let S := Submonoid.powers a
      have := congrArg (fun k => k.hom (M.localizedModuleMkLinearMap S x)) h
      change IsLocalizedModule.map S (M.localizedModuleMkLinearMap S) (N.localizedModuleMkLinearMap S) φ.hom
        (M.localizedModuleMkLinearMap S x) = 0 at this
      rw [IsLocalizedModule.map_apply, IsLocalizedModule.eq_zero_iff S] at this
      obtain ⟨⟨c, n, rfl⟩, hc⟩ := this
      exact ⟨n, hc⟩
    apply ModuleCat.hom_ext
    ext x
    obtain ⟨n, hn⟩ := key f hf x
    obtain ⟨m, hm⟩ := key g hg x
    obtain ⟨p, q, hpq⟩ := hfg.pow (m := n) (n := m)
    show φ.hom x = 0
    calc φ.hom x = (p * f ^ n + q * g ^ m) • φ.hom x := by rw [hpq, one_smul]
      _ = 0 := by rw [add_smul, mul_smul, mul_smul, hn, hm, smul_zero, smul_zero, add_zero]
  · intro hf hg _ _ _
    have f0 : f ≠ 0 := by
      rintro rfl; exact hg (isCoprime_zero_left.1 hfg)
    let A := Localization (Submonoid.powers f)
    let B := Localization (Submonoid.powers g)
    let i : R →ₗ[R] A × B := (Algebra.linearMap R A).prod (Algebra.linearMap R B)
    have hi : Function.Injective i := by
      intro x y h
      exact IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors f0) (congrArg Prod.fst h)
    have hz : (LinearMap.range i).mkQ.comp i = 0 :=
      LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    let S : ShortComplex (ModuleCat R) := ShortComplex.moduleCatMk i (LinearMap.range i).mkQ hz
    have hS : S.ShortExact :=
      { exact := by
          rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
          exact (Submodule.ker_mkQ _).symm
        mono_f := (ModuleCat.mono_iff_injective _).2 hi
        epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }
    refine ⟨S.X₃, S.X₁, hS.singleδ, ?_, ?_, ?_⟩
    · intro h0
      obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished (𝟙 _)
        (show 𝟙 _ ≫ hS.singleδ = 0 by rw [h0, comp_zero])
      obtain ⟨s', rfl⟩ := (DerivedCategory.singleFunctor (ModuleCat R) 0).map_surjective s
      change 𝟙 ((DerivedCategory.singleFunctor (ModuleCat R) 0).obj S.X₃) =
        (DerivedCategory.singleFunctor (ModuleCat R) 0).map s' ≫
          (DerivedCategory.singleFunctor (ModuleCat R) 0).map S.g at hs
      rw [← Functor.map_comp] at hs
      have hs' : 𝟙 S.X₃ = s' ≫ S.g :=
        (DerivedCategory.singleFunctor (ModuleCat R) 0).map_injective
          (((DerivedCategory.singleFunctor (ModuleCat R) 0).map_id _).trans hs)
      let σ : ((A × B) ⧸ LinearMap.range i) →ₗ[R] A × B := s'.hom
      have hσ : ∀ z, (LinearMap.range i).mkQ (σ z) = z := fun z =>
        (congrArg (fun k => k.hom z) hs').symm
      have mem : ∀ x : A × B, ((LinearMap.id : A × B →ₗ[R] A × B) - σ ∘ₗ (LinearMap.range i).mkQ : A × B →ₗ[R] A × B) x ∈ LinearMap.range i := by
        intro x
        refine (Submodule.Quotient.mk_eq_zero _).1 ?_
        show (LinearMap.range i).mkQ (x - σ ((LinearMap.range i).mkQ x)) = 0
        rw [map_sub, hσ, sub_self]
      let r : A × B →ₗ[R] R := (LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ
        LinearMap.codRestrict (LinearMap.range i) _ mem
      have ri : r (i 1) = 1 := by
        apply hi
        show i ((LinearEquiv.ofInjective i hi).symm _) = i 1
        rw [← LinearEquiv.ofInjective_apply (h := hi), LinearEquiv.apply_symm_apply]
        have z : (LinearMap.range i).mkQ (i 1) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨1, rfl⟩
        show i 1 - σ ((LinearMap.range i).mkQ (i 1)) = i 1
        rw [z, map_zero, sub_zero]
      have z1 := OMA_H_S.van f hf (r ∘ₗ LinearMap.inl R A B) 1
      have z2 := OMA_H_S.van g hg (r ∘ₗ LinearMap.inr R A B) 1
      have : i 1 = LinearMap.inl R A B 1 + LinearMap.inr R A B 1 := by
        ext <;> simp [i]
      rw [this, map_add] at ri
      simp only [LinearMap.comp_apply] at z1 z2
      rw [z1, z2, add_zero] at ri
      exact zero_ne_one ri
    all_goals
      have van3 : ∀ a : R, IsSplitMono ((OMA.S_mo_407069.res a).map S.f) →
          ∀ [HasDerivedCategory (ModuleCat (Localization (Submonoid.powers a)))],
          (OMA.S_mo_407069.res a).mapDerivedCategory.map hS.singleδ = 0 := by
        intro a _ _
        have d := (OMA.S_mo_407069.res a).mapDerivedCategory.map_distinguished _ hS.singleTriangle_distinguished
        have n := (OMA.S_mo_407069.res a).mapDerivedCategorySingleFunctor 0
        have m : IsSplitMono ((OMA.S_mo_407069.res a).mapDerivedCategory.map
            ((DerivedCategory.singleFunctor (ModuleCat R) 0).map S.f)) := by
          have e := NatIso.naturality_2 ((OMA.S_mo_407069.res a).mapDerivedCategorySingleFunctor 0) S.f
          dsimp at e
          rw [← e]
          infer_instance
        have z := comp_distTriang_mor_zero₃₁ _ d
        have : Mono (((OMA.S_mo_407069.res a).mapDerivedCategory.mapTriangle.obj hS.singleTriangle).mor₁⟦(1:ℤ)⟧') := by
          have : IsSplitMono (((OMA.S_mo_407069.res a).mapDerivedCategory.mapTriangle.obj hS.singleTriangle).mor₁) := m
          infer_instance
        have z3 := zero_of_comp_mono _ z
        exact zero_of_comp_mono (((OMA.S_mo_407069.res a).mapDerivedCategory.commShiftIso (1:ℤ)).hom.app _) z3
    · exact van3 f (OMA_H_S.ret f S.X₂ S.f (LinearMap.fst R A B) (fun r => rfl))
    · exact van3 g (OMA_H_S.ret g S.X₂ S.f (LinearMap.snd R A B) (fun r => rfl))
