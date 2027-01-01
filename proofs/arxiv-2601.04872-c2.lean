import OMAStatements.S_arxiv_2601_04872_c2
import Mathlib

namespace Dfct
open OMA.S_arxiv_2601_04872_c2 IsLocalRing

variable {K L : Type} [Field K] [Field L] [Algebra K L]

noncomputable local instance (w : ValuationSubring L) : Algebra (restr K w) w :=
  ((algebraMap K L).restrict (restr K w) w fun _ h => h).toAlgebra

private lemma am (w : ValuationSubring L) (a : restr K w) :
    ((algebraMap (restr K w) w a : w) : L) = algebraMap K L (a : K) := rfl

local instance (w : ValuationSubring L) : IsScalarTower (restr K w) w L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private lemma dvr (v : ValuationSubring K) (hv : v ≠ ⊤) (ha : MulArchimedean v.ValueGroup)
    (hd : ¬ DenselyOrdered v.ValueGroup) : IsDiscreteValuationRing v := by
  have hpir : IsPrincipalIdealRing v := by
    have hi : Valuation.Integers v.valuation v :=
      { hom_inj := Subtype.val_injective
        map_le_one := fun a => v.valuation_le_one a
        exists_of_le_one := fun {r} hr => ⟨⟨r, v.mem_of_valuation_le_one r hr⟩, rfl⟩ }
    have hs := v.valuation_surjective
    have : MulArchimedean (MonoidHom.mrange v.valuation) := inferInstance
    rw [hi.isPrincipalIdealRing_iff_not_denselyOrdered]
    intro h
    apply hd
    rw [hs.range_eq] at h
    refine ⟨fun a b hab => ?_⟩
    obtain ⟨c, h1, h2⟩ := h.dense ⟨a, trivial⟩ ⟨b, trivial⟩ hab
    exact ⟨c, h1, h2⟩
  have hnf : ¬ IsField v := by
    intro hf
    apply hv
    refine top_unique fun x _ => ?_
    rcases v.mem_or_inv_mem x with h | h
    · exact h
    · by_cases hx : x = 0
      · rw [hx]; exact v.zero_mem
      · obtain ⟨y, hy⟩ := hf.mul_inv_cancel (a := ⟨x⁻¹, h⟩) (by
          intro h0; exact inv_ne_zero hx (congrArg Subtype.val h0))
        have h2 : x⁻¹ * (y : K) = 1 := congrArg Subtype.val hy
        have : (y : K) = x := by field_simp at h2; exact h2
        rw [← this]; exact y.2
  exact { not_a_field' := fun h => hnf (IsLocalRing.isField_iff_maximalIdeal_eq.2 h) }

private lemma integral_iff [FiniteDimensional K L] (w : ValuationSubring L) (hu : Unibranched K w)
    [IsDiscreteValuationRing (restr K w)] (x : L) : x ∈ w ↔ IsIntegral (restr K w) x := by
  have e := iInf_valuationSubring_superset (K := L) (s := Set.range (algebraMap (restr K w) L))
  have hcl : Subring.closure (Set.range (algebraMap (restr K w) L)) = (algebraMap (restr K w) L).range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  have h1 : x ∈ (⨅ V : {V : ValuationSubring L // Set.range (algebraMap (restr K w) L) ⊆ V.toSubring},
      V.1.toSubring) ↔ x ∈ w := by
    rw [Subring.mem_iInf]
    constructor
    · intro h
      exact h ⟨w, by rintro _ ⟨a, rfl⟩; exact a.2⟩
    · rintro hx ⟨V, hV⟩
      have hle : restr K w ≤ restr K V := fun a ha => hV ⟨⟨a, ha⟩, rfl⟩
      rcases ValuationSubring.eq_self_or_eq_top_of_le hle with h | h
      · have hVw := hu V h.symm
        subst hVw; exact hx
      · have hi : IsIntegral V x := by
          have hx := Algebra.IsIntegral.isIntegral (R := K) x
          obtain ⟨p, hp, hpx⟩ := hx
          have hK : ∀ a : K, algebraMap K L a ∈ V := fun a => by
            have : a ∈ restr K V := by rw [h]; trivial
            exact this
          refine ⟨p.map ((algebraMap K L).codRestrict V hK), hp.map _, ?_⟩
          rw [Polynomial.eval₂_map]; exact hpx
        obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
        rw [← hy]; exact y.2
  rw [← h1, e]
  show x ∈ integralClosure _ L ↔ _
  rw [mem_integralClosure_iff]
  constructor
  · rintro ⟨p, hp, hx⟩
    have hs : ∀ y : Subring.closure (Set.range (algebraMap (restr K w) L)), ∃ a : restr K w,
        algebraMap (restr K w) L a = y := fun y => by
      exact (le_of_eq hcl) y.2
    have hinj : Function.Injective (algebraMap (restr K w) L) :=
      (algebraMap K L).injective.comp Subtype.val_injective
    have hmem : ∀ a : restr K w, algebraMap (restr K w) L a ∈
      Subring.closure (Set.range (algebraMap (restr K w) L)) := fun a => Subring.subset_closure ⟨a, rfl⟩
    let g := (algebraMap (restr K w) L).codRestrict (Subring.closure (Set.range (algebraMap (restr K w) L))) hmem
    have hg : Function.Surjective g := fun y => by
      obtain ⟨a, ha⟩ := hs y; exact ⟨a, Subtype.ext ha⟩
    have hp' : p ∈ Polynomial.lifts g := by
      rw [Polynomial.lifts_iff_coeff_lifts]; exact fun n => hg _
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hp' hp
    refine ⟨q, hqm, ?_⟩
    rw [← hq, Polynomial.eval₂_map] at hx
    exact hx
  · rintro ⟨p, hp, hx⟩
    have hmem : ∀ a : restr K w, algebraMap (restr K w) L a ∈
      Subring.closure (Set.range (algebraMap (restr K w) L)) := fun a => Subring.subset_closure ⟨a, rfl⟩
    refine ⟨p.map ((algebraMap (restr K w) L).codRestrict _ hmem), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hx

private lemma unit_iff (w : ValuationSubring L) (x : Lˣ) :
    x ∈ w.unitGroup ↔ ∃ u : wˣ, ((u : w) : L) = x := by
  rw [ValuationSubring.mem_unitGroup_iff]
  constructor
  · intro h
    have hx : (x : L) ∈ w := w.mem_of_valuation_le_one _ h.le
    have : IsUnit (⟨x, hx⟩ : w) := (w.valuation_eq_one_iff ⟨x, hx⟩).2 h
    exact ⟨this.unit, rfl⟩
  · rintro ⟨u, hu⟩
    rw [← hu]; exact w.valuation_unit u

private lemma unif {F : Type} [Field F] (v : ValuationSubring F) [IsDiscreteValuationRing v] {ϖ : v}
    (h : Irreducible ϖ) (x : Fˣ) : ∃ (n : ℤ) (u : vˣ), (x : F) = (ϖ : F) ^ n * ((u : v) : F) := by
  have h0 : (ϖ : F) ≠ 0 := fun h' => h.ne_zero (Subtype.ext h')
  have key : ∀ y : v, y ≠ 0 → ∃ (n : ℕ) (u : vˣ), (y : F) = (ϖ : F) ^ n * ((u : v) : F) := by
    intro y hy
    obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy h
    exact ⟨n, u, by rw [hn]; push_cast; ring⟩
  rcases v.mem_or_inv_mem (x : F) with hx | hx
  · obtain ⟨n, u, hn⟩ := key ⟨x, hx⟩ (fun h' => x.ne_zero (congrArg Subtype.val h'))
    exact ⟨n, u, by simpa using hn⟩
  · obtain ⟨n, u, hn⟩ := key ⟨(x : F)⁻¹, hx⟩ (fun h' => inv_ne_zero x.ne_zero (congrArg Subtype.val h'))
    refine ⟨-n, u⁻¹, ?_⟩
    have hu : ((u : v) : F) * (((u⁻¹ : vˣ) : v) : F) = 1 := by
      have := congrArg Subtype.val u.mul_inv; exact this
    have hu0 : ((u : v) : F) ≠ 0 := left_ne_zero_of_mul_eq_one hu
    have hn' : (x : F)⁻¹ = (ϖ : F) ^ n * ((u : v) : F) := hn
    rw [← inv_inv (x : F), hn', eq_inv_of_mul_eq_one_right hu, zpow_neg, zpow_natCast, mul_inv]

private lemma zpow_unit {F : Type} [Field F] (v : ValuationSubring F) {ϖ : v}
    (h : Irreducible ϖ) (n : ℤ) (u : vˣ) (he : (ϖ : F) ^ n = ((u : v) : F)) : n = 0 := by
  have h0 : (ϖ : F) ≠ 0 := fun h' => h.ne_zero (Subtype.ext h')
  have nat : ∀ (n : ℕ) (u : vˣ), (ϖ : F) ^ n = ((u : v) : F) → n = 0 := by
    intro n u he
    have h1 : ϖ ^ n = (u : v) := Subtype.ext (by push_cast; exact he)
    by_contra hn
    exact h.not_isUnit ((isUnit_pow_iff hn).1 (h1 ▸ u.isUnit))
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast] at he; simp [nat m u he]
  · have hu : ((u : v) : F) * (((u⁻¹ : vˣ) : v) : F) = 1 := by
      have := congrArg Subtype.val u.mul_inv; exact this
    rw [zpow_neg, zpow_natCast] at he
    have : (ϖ : F) ^ m = (((u⁻¹ : vˣ) : v) : F) := by
      rw [← inv_inv ((ϖ : F) ^ m), he]; exact (eq_inv_of_mul_eq_one_right hu).symm
    simp [nat m _ this]

private lemma index_eq (w : ValuationSubring L) [IsDiscreteValuationRing (restr K w)]
    [IsDiscreteValuationRing w] {π : restr K w} {ϖ : w} (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    (e : ℕ) (u : wˣ) (h : algebraMap K L (π : K) = (ϖ : L) ^ e * ((u : w) : L)) :
    valueIndex K w = e := by
  have h0 : (ϖ : L) ≠ 0 := fun h' => hϖ.ne_zero (Subtype.ext h')
  let t : Lˣ := Units.mk0 (ϖ : L) h0
  set H := (Units.map (algebraMap K L : K →* L)).range ⊔ w.unitGroup with hH
  let φ : Multiplicative ℤ →* Lˣ ⧸ w.unitGroup := (QuotientGroup.mk' w.unitGroup).comp (zpowersHom Lˣ t)
  have hφ : ∀ n : ℤ, φ (Multiplicative.ofAdd n) = QuotientGroup.mk' w.unitGroup (t ^ n) := fun n => by
    simp [φ, zpowersHom_apply]
  have hs : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨n, a, ha⟩ := unif w hϖ x
    refine ⟨Multiplicative.ofAdd n, ?_⟩
    rw [hφ, QuotientGroup.mk'_eq_mk']
    refine ⟨(t ^ n)⁻¹ * x, (unit_iff w _).2 ⟨a, ?_⟩, by simp⟩
    push_cast
    rw [ha]; simp only [t, Units.val_mk0]
    rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ h0), one_mul]
  have hc : (H.map (QuotientGroup.mk' w.unitGroup)).comap φ = Subgroup.zpowers (Multiplicative.ofAdd (e : ℤ)) := by
    ext n
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective n
    rw [Subgroup.mem_comap, hφ, ← Subgroup.mem_comap, QuotientGroup.comap_map_mk', hH,
      sup_comm, sup_assoc, sup_idem, Subgroup.mem_sup, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, y, hy, hay⟩
      obtain ⟨b, hb⟩ := (unit_iff w y).1 hy
      obtain ⟨m, c, hc⟩ := unif (restr K w) hπ a
      let c' : wˣ := Units.map (algebraMap (restr K w) w : restr K w →* w) c
      have hc' : ((c' : w) : L) = algebraMap K L ((c : restr K w) : K) := rfl
      have hay' : algebraMap K L (a : K) * (y : L) = (ϖ : L) ^ n := by
        have := congrArg Units.val hay
        simpa [t] using this
      rw [hc, map_mul, map_zpow₀, h, mul_zpow, ← hb, ← hc'] at hay'
      have hz : (((u ^ m * c' * b : wˣ) : w) : L) = ((u : w) : L) ^ m * ((c' : w) : L) * ((b : w) : L) := by
        have hm : (((u ^ m : wˣ) : w) : L) = ((u : w) : L) ^ m := by
          have := congrArg Units.val (map_zpow (Units.map (w.subtype : w →* L)) u m)
          exact this.trans (Units.val_zpow_eq_zpow_val _ _)
        push_cast
        rw [hm]
      have := zpow_unit w hϖ (n - e * m) (u ^ m * c' * b) (by
        rw [hz, zpow_sub₀ h0, div_eq_iff (zpow_ne_zero _ h0), ← hay', zpow_mul, zpow_natCast]; ring)
      refine ⟨m, ?_⟩
      rw [← ofAdd_zsmul]
      congr 1
      simp only [smul_eq_mul]; linarith
    · rintro ⟨m, hm⟩
      rw [← ofAdd_zsmul] at hm
      have hm : m * (e : ℤ) = n := Multiplicative.ofAdd.injective hm
      have hp0 : (π : K) ≠ 0 := fun h' => hπ.ne_zero (Subtype.ext h')
      refine ⟨_, ⟨Units.mk0 _ hp0 ^ m, rfl⟩, (Units.map (w.subtype : w →* L) u ^ m)⁻¹,
        inv_mem (zpow_mem ((unit_iff w _).2 ⟨u, rfl⟩) _), ?_⟩
      ext
      have hu0 : ((u : w) : L) ≠ 0 := (Units.map (w.subtype : w →* L) u).ne_zero
      have : ((w.subtype : w →* L) (u : w)) = ((u : w) : L) := rfl
      simp only [map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.coe_map, Units.val_mk0,
        MonoidHom.coe_coe, h, t, mul_zpow, Units.val_inv_eq_inv_val]
      rw [← hm, mul_comm m, zpow_mul, zpow_natCast]
      exact mul_inv_cancel_right₀ (zpow_ne_zero _ hu0) _
  have h1 := Subgroup.index_comap_of_surjective (H.map (QuotientGroup.mk' w.unitGroup)) hs
  have h2 : (H.map (QuotientGroup.mk' w.unitGroup)).index = H.index :=
    Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _) (by
      rw [QuotientGroup.ker_mk']; exact le_sup_right)
  have h3 : (Subgroup.zpowers (Multiplicative.ofAdd (e : ℤ))).index = e := by
    have := Int.index_zmultiples (e : ℤ)
    rw [Int.natAbs_natCast] at this
    exact this
  rw [valueIndex, ← hH, ← h2, ← h1, hc, h3]

private lemma fundamental [FiniteDimensional K L] [Algebra.IsSeparable K L] (w : ValuationSubring L)
    (hu : Unibranched K w) [IsDiscreteValuationRing (restr K w)] :
    Module.finrank K L = valueIndex K w * residueDegree K w := by
  have : IsIntegralClosure w (restr K w) L :=
    { algebraMap_injective := Subtype.val_injective
      isIntegral_iff := fun {x} => by
        rw [← integral_iff w hu]
        exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩ }
  have hfin : Module.Finite (restr K w) w := IsIntegralClosure.finite (restr K w) K L w
  have hinj : Function.Injective (algebraMap (restr K w) w) := fun a b hab =>
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val hab))
  have : Module.IsTorsionFree (restr K w) w := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : IsNoetherianRing w := IsNoetherianRing.of_finite (restr K w) w
  have hint : Algebra.IsIntegral (restr K w) w := inferInstance
  have hnf : maximalIdeal w ≠ ⊥ := by
    intro hb
    have hf : IsField w := IsLocalRing.isField_iff_maximalIdeal_eq.2 hb
    exact IsDiscreteValuationRing.not_isField (restr K w) (isField_of_isIntegral_of_isField hinj hf)
  have hpir : IsPrincipalIdealRing w := by
    have ht : IsNoetherianRing w ↔ IsPrincipalIdealRing w := (IsBezout.TFAE (R := w)).out 0 1
    exact ht.1 this
  have : IsDiscreteValuationRing w := { not_a_field' := hnf }
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (restr K w)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible w
  have hπ0 : algebraMap (restr K w) w π ≠ 0 := fun h => hπ.ne_zero (hinj (by rw [h, map_zero]))
  obtain ⟨e, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ0 hϖ
  have hidx := index_eq w hπ hϖ e u (by
    have := congrArg Subtype.val he
    rw [am] at this; rw [this]; push_cast; ring)
  have hmb : maximalIdeal (restr K w) ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hram := Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing w K L hmb
  have hlo : (maximalIdeal w).LiesOver (maximalIdeal (restr K w)) := inferInstance
  have e1 : Ideal.ramificationIdx' (maximalIdeal (restr K w)) (maximalIdeal w) = e := by
    have hmap : (maximalIdeal (restr K w)).map (algebraMap (restr K w) w) = maximalIdeal w ^ e := by
      rw [hπ.maximalIdeal_eq, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, he,
        Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
      exact ⟨u⁻¹, by rw [mul_comm]; simp⟩
    apply Ideal.ramificationIdx'_spec
    · rw [hmap]
    · rw [hmap]
      intro hle
      have := (Ideal.pow_right_strictAnti _ hnf (Ideal.IsPrime.ne_top inferInstance)) (Nat.lt_succ_self e)
      exact absurd hle (not_le_of_gt this)
  have e2 : Ideal.inertiaDeg' (maximalIdeal (restr K w)) (maximalIdeal w) = residueDegree K w := by
    rw [Ideal.inertiaDeg'_algebraMap]
    have hk : RingHom.ker (toResidue K w) = maximalIdeal (restr K w) := by
      ext a
      rw [RingHom.mem_ker, hlo.over]
      show residue w (algebraMap (restr K w) w a) = 0 ↔ _
      rw [residue_eq_zero_iff]; rfl
    let i : (restr K w ⧸ maximalIdeal (restr K w)) ≃+* (toResidue K w).range :=
      (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivRange (toResidue K w))
    refine Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) ?_
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_)
    rfl
  rw [← hram, e1, e2, hidx]

end Dfct

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872_c2.main := by
  intro K L _ _ _ _ _ w hu ht ha hne
  by_contra hd
  have := Dfct.dvr _ ht ha hd
  exact hne (Dfct.fundamental w hu)
