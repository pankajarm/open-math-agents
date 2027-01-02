import OMAStatements.S_mo_293777_c2
import Mathlib

namespace OMA.P_mo_293777_c2
open OMA.S_mo_293777_c2
open scoped Polynomial nonZeroDivisors

/-- Units of fractional ideals of a Dedekind domain with finitely many primes are f.g. -/
theorem fg_units (S F : Type) [CommRing S] [IsDedekindDomain S] [Field F] [Algebra S F]
    [IsFractionRing S F] (h : {I : Ideal S | I.IsPrime}.Finite) :
    Group.FG (FractionalIdeal S⁰ F)ˣ := by
  classical
  let T : Set (FractionalIdeal S⁰ F)ˣ :=
    {u | ∃ P : Ideal S, P.IsPrime ∧ (u : FractionalIdeal S⁰ F) = P}
  have hT : T.Finite := by
    have : (fun u : (FractionalIdeal S⁰ F)ˣ => (u : FractionalIdeal S⁰ F)) '' T ⊆
        (fun P : Ideal S => (P : FractionalIdeal S⁰ F)) '' {I : Ideal S | I.IsPrime} := by
      rintro _ ⟨u, ⟨P, hP, hu⟩, rfl⟩
      exact ⟨P, hP, hu.symm⟩
    exact Set.Finite.of_finite_image ((h.image _).subset this) (Units.val_injective.injOn)
  have key : ∀ J : Ideal S, J ≠ 0 → ∀ u : (FractionalIdeal S⁰ F)ˣ,
      (u : FractionalIdeal S⁰ F) = J → u ∈ Subgroup.closure T := by
    intro J
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact absurd rfl h
    | h₂ x hx =>
      intro _ u hu
      have : u = 1 := by
        ext1
        rw [hu, Ideal.isUnit_iff.mp hx]; simp
      rw [this]; exact one_mem _
    | h₃ a p ha hp ih =>
      intro _ u hu
      have hp0 : (p : FractionalIdeal S⁰ F) ≠ 0 := by
        simpa using hp.ne_zero
      have hv : Units.mk0 (p : FractionalIdeal S⁰ F) hp0 ∈ Subgroup.closure T :=
        Subgroup.subset_closure ⟨p, Ideal.isPrime_of_prime hp, rfl⟩
      have ha0 : (a : FractionalIdeal S⁰ F) ≠ 0 := by simpa using ha
      have : u = Units.mk0 (p : FractionalIdeal S⁰ F) hp0 * Units.mk0 (a : FractionalIdeal S⁰ F) ha0 := by
        ext1
        simp [hu]
      rw [this]
      exact mul_mem hv (ih ha _ rfl)
  refine ⟨⟨hT.toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  intro u _
  obtain ⟨a, J, ha, hJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (u : FractionalIdeal S⁰ F)
  have hJ0 : J ≠ 0 := by
    rintro rfl
    simp at hJ
  have ha' : (Ideal.span {a} : Ideal S) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact ha
  have hJF : (J : FractionalIdeal S⁰ F) ≠ 0 := by simpa using hJ0
  have haF : ((Ideal.span {a} : Ideal S) : FractionalIdeal S⁰ F) ≠ 0 := by
    exact FractionalIdeal.coeIdeal_ne_zero.mpr ha'
  have e : u = (Units.mk0 _ haF)⁻¹ * Units.mk0 _ hJF := by
    rw [eq_inv_mul_iff_mul_eq]
    ext1
    have hane : algebraMap S F a ≠ 0 := by simpa using ha
    simp only [Units.val_mul, Units.val_mk0]
    rw [hJ, FractionalIdeal.coeIdeal_span_singleton, ← mul_assoc,
      FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hane,
      FractionalIdeal.spanSingleton_one, one_mul]
  rw [e]
  exact mul_mem (inv_mem (key _ ha' _ rfl)) (key _ hJ0 _ rfl)

theorem dvr (k : Type) [Field k] : IsDiscreteValuationRing (infinityRing k) := by
  classical
  let v := @RatFunc.inftyValuation k _ (Classical.decEq _)
  have : IsCyclic (MonoidWithZeroHom.valueGroup (.ofClass v)) := inferInstance
  have : Nontrivial (MonoidWithZeroHom.valueGroup (.ofClass v)) := inferInstance
  exact Valuation.valuationSubring_isDiscreteValuationRing v

theorem fg_pic (k F : Type) [Field k] [Finite k] [Field F] [Algebra k[X] F]
    [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F] : Group.FG (Pic k F) := by
  classical
  have := Fintype.ofFinite k
  have : FunctionField k F := inferInstance
  have : IsDiscreteValuationRing (infinityRing k) := dvr k
  have : Module.IsTorsionFree (infinityRing k) (ringAtInfinity k F) := by
    have : FaithfulSMul (infinityRing k) F := by
      rw [faithfulSMul_iff_algebraMap_injective,
        IsScalarTower.algebraMap_eq (infinityRing k) (RatFunc k) F]
      exact (algebraMap (RatFunc k) F).injective.comp Subtype.val_injective
    have : FaithfulSMul (infinityRing k) (ringAtInfinity k F) := by
      rw [faithfulSMul_iff_algebraMap_injective]
      intro a b hab
      exact FaithfulSMul.algebraMap_injective (infinityRing k) F (congrArg Subtype.val hab)
    infer_instance
  have : IsDedekindDomain (ringAtInfinity k F) :=
    integralClosure.isDedekindDomain (infinityRing k) (RatFunc k) F
  have hfin : {I : Ideal (ringAtInfinity k F) | I.IsPrime}.Finite := by
    refine Set.Finite.subset (((Set.finite_singleton ⊥).union
      (IsDedekindDomain.primesOver_finite
        (IsLocalRing.maximalIdeal (infinityRing k)) (ringAtInfinity k F)))) ?_
    intro I hI
    have hI : I.IsPrime := hI
    by_cases h0 : I = ⊥
    · exact Or.inl h0
    · right
      refine ⟨hI, ⟨?_⟩⟩
      have hm : (I.under (infinityRing k)).IsMaximal := by
        have := hI.isMaximal h0
        exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal I
      exact (IsLocalRing.eq_maximalIdeal hm).symm
  have hK := fg_units (ringAtInfinity k F) F hfin
  let π : Divisors k F →* Pic k F := QuotientGroup.mk' (principalDivisors k F)
  let ι : (FractionalIdeal (ringAtInfinity k F)⁰ F)ˣ →* Pic k F :=
    π.comp (MonoidHom.inr _ _)
  have hR : ι.range.FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  let R := FunctionField.ringOfIntegers k F
  have hC : Finite ((FractionalIdeal R⁰ F)ˣ ⧸ (toPrincipalIdeal R F).range) :=
    Finite.of_equiv _ (ClassGroup.equiv (R := R) F).toEquiv
  let rep : ((FractionalIdeal R⁰ F)ˣ ⧸ (toPrincipalIdeal R F).range) → Pic k F :=
    fun c => π (c.out, 1)
  have hS : (Subgroup.closure (Set.range rep)).FG :=
    ⟨(Set.finite_range rep).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  refine ⟨?_⟩
  have : (⊤ : Subgroup (Pic k F)) = Subgroup.closure (Set.range rep) ⊔ ι.range := by
    refine le_antisymm (fun x _ => ?_) le_top
    obtain ⟨⟨I, J⟩, rfl⟩ := QuotientGroup.mk'_surjective (principalDivisors k F) x
    obtain ⟨f, hf⟩ : (QuotientGroup.mk I : _ ⧸ (toPrincipalIdeal R F).range).out⁻¹ * I ∈
        (toPrincipalIdeal R F).range := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    have hx : π (I, J) = rep (QuotientGroup.mk I) *
        ι ((toPrincipalIdeal (ringAtInfinity k F) F f)⁻¹ * J) := by
      have h1 : π (toPrincipalIdeal R F f, toPrincipalIdeal (ringAtInfinity k F) F f) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨f, rfl⟩
      have h2 : ((I, J) : Divisors k F) =
          (toPrincipalIdeal R F f, toPrincipalIdeal (ringAtInfinity k F) F f) *
          (((QuotientGroup.mk I : _ ⧸ (toPrincipalIdeal R F).range).out, 1) *
            (1, (toPrincipalIdeal (ringAtInfinity k F) F f)⁻¹ * J)) := by
        rw [hf]
        ext1 <;> simp
      rw [h2, map_mul, h1]
      exact (one_mul _).trans (map_mul π _ _)
    change π (I, J) ∈ _
    rw [hx]
    exact mul_mem (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨_, rfl⟩))
      (Subgroup.mem_sup_right ⟨_, rfl⟩)
  rw [this]
  exact hS.sup hR

theorem fg_sub (G : Type) [CommGroup G] [Group.FG G] (H : Subgroup G) : H.FG := by
  have : IsNoetherian ℤ (Additive G) := inferInstance
  have h := this.noetherian (AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup H))
  rw [Submodule.fg_iff_addSubgroup_fg] at h
  exact (Subgroup.fg_iff_add_fg H).mpr (by simpa using h)

end OMA.P_mo_293777_c2

theorem OMA.solution : type_of% @OMA.S_mo_293777_c2.main := by
  intro k F _ _ _ _ _ _ _ _
  have h := OMA.P_mo_293777_c2.fg_pic k F
  refine ⟨h, fun H =>
    @OMA.P_mo_293777_c2.fg_sub _ (QuotientGroup.Quotient.commGroup _) h H⟩
