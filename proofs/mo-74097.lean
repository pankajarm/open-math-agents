import OMAStatements.S_mo_74097

noncomputable section

namespace OMA_mo_74097_Proof

open OMA.S_mo_74097

section InjectiveHelpers

private lemma inclR_injective (R : Type) [CommRing R] [IsDomain R] : Function.Injective (inclR R) :=
  IsFractionRing.injective R (FractionRing R)

private lemma projQ_surjective (R : Type) [CommRing R] [IsDomain R] : Function.Surjective (projQ R) :=
  Submodule.mkQ_surjective (rSubQ R)

variable (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

private lemma fractionRing_injective : Module.Injective R (FractionRing R) := by
  rw [← Module.Baer.iff_injective]
  intro I g
  rcases Submodule.IsPrincipal.principal I with ⟨a, rfl⟩
  by_cases ha : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    rw [ha, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hx
    subst hx
    change (0 : FractionRing R) = g 0
    rw [map_zero]
  · let ha_mem : a ∈ Submodule.span R ({a} : Set R) := Submodule.subset_span (Set.mem_singleton a)
    let q : FractionRing R := (algebraMap R (FractionRing R) a)⁻¹ * g ⟨a, ha_mem⟩
    refine ⟨LinearMap.toSpanSingleton R (FractionRing R) q, fun x hx => ?_⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    have h1 : (⟨r • a, hx⟩ : Submodule.span R ({a} : Set R)) = r • ⟨a, ha_mem⟩ := rfl
    rw [h1, map_smul g, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_smul]
    simp only [Algebra.smul_def, q]
    have ha' : algebraMap R (FractionRing R) a ≠ 0 := by
      intro h0
      exact ha (IsFractionRing.injective R (FractionRing R) (by rw [h0, map_zero]))
    calc algebraMap R (FractionRing R) r *
          (algebraMap R (FractionRing R) a *
            ((algebraMap R (FractionRing R) a)⁻¹ * g ⟨a, ha_mem⟩))
        = algebraMap R (FractionRing R) r *
          ((algebraMap R (FractionRing R) a * (algebraMap R (FractionRing R) a)⁻¹) *
            g ⟨a, ha_mem⟩) := by ring
      _ = algebraMap R (FractionRing R) r * g ⟨a, ha_mem⟩ := by
          rw [mul_inv_cancel₀ ha', one_mul]

private lemma qModR_injective : Module.Injective R (QModR R) := by
  rw [← Module.Baer.iff_injective]
  intro I g
  rcases Submodule.IsPrincipal.principal I with ⟨a, rfl⟩
  by_cases ha : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    rw [ha, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hx
    subst hx
    change (0 : QModR R) = g 0
    rw [map_zero]
  · let ha_mem : a ∈ Submodule.span R ({a} : Set R) := Submodule.subset_span (Set.mem_singleton a)
    rcases projQ_surjective R (g ⟨a, ha_mem⟩) with ⟨y, hy⟩
    let q : QModR R := projQ R ((algebraMap R (FractionRing R) a)⁻¹ * y)
    refine ⟨LinearMap.toSpanSingleton R (QModR R) q, fun x hx => ?_⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    have h1 : (⟨r • a, hx⟩ : Submodule.span R ({a} : Set R)) = r • ⟨a, ha_mem⟩ := rfl
    rw [h1, map_smul g, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_smul]
    simp only [q]
    rw [← map_smul (projQ R), ← map_smul (projQ R), ← hy, ← map_smul (projQ R)]
    congr 1
    simp only [Algebra.smul_def]
    have ha' : algebraMap R (FractionRing R) a ≠ 0 := by
      intro h0
      exact ha (IsFractionRing.injective R (FractionRing R) (by rw [h0, map_zero]))
    calc algebraMap R (FractionRing R) r *
          (algebraMap R (FractionRing R) a *
            ((algebraMap R (FractionRing R) a)⁻¹ * y))
        = algebraMap R (FractionRing R) r *
          ((algebraMap R (FractionRing R) a * (algebraMap R (FractionRing R) a)⁻¹) * y) := by ring
      _ = algebraMap R (FractionRing R) r * y := by rw [mul_inv_cancel₀ ha', one_mul]

omit [IsPrincipalIdealRing R] in
/-- Lift a linear map `M →ₗ[R] Q/R` along `projQ R` when `M` is projective. -/
private lemma lift_projQ {M : Type*} [AddCommGroup M] [Module R M] [Module.Projective R M]
    (g : M →ₗ[R] QModR R) :
    ∃ gLift : M →ₗ[R] FractionRing R, (projQ R).comp gLift = g :=
  Module.projective_lifting_property (projQ R) g (projQ_surjective R)

omit [IsPrincipalIdealRing R] in
/-- Pull back a linear map `f : M →ₗ[R] FractionRing R` with `projQ ∘ f = 0` to `M →ₗ[R] R`. -/
private lemma pullback_inclR {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] FractionRing R) (hf : (projQ R).comp f = 0) :
    ∃ f₀ : M →ₗ[R] R, (inclR R).comp f₀ = f := by
  have hmem : ∀ m : M, ∃ r : R, inclR R r = f m := fun m => by
    have h0 := LinearMap.congr_fun hf m
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
    exact (Submodule.Quotient.mk_eq_zero (rSubQ R)).mp h0
  refine ⟨{
    toFun := fun m => Classical.choose (hmem m)
    map_add' := fun m₁ m₂ => by
      apply inclR_injective R
      rw [map_add (inclR R), Classical.choose_spec (hmem (m₁ + m₂)),
        Classical.choose_spec (hmem m₁), Classical.choose_spec (hmem m₂), map_add]
    map_smul' := fun r m => by
      apply inclR_injective R
      rw [map_smul (inclR R), Classical.choose_spec (hmem (r • m)),
        Classical.choose_spec (hmem m), map_smul]
      rfl }, ?_⟩
  ext m
  exact Classical.choose_spec (hmem m)

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- Extend a linear map from a submodule `S ≤ M` into an injective module `E`. -/
private lemma extend_from_submodule {M E : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] [Module.Injective R E]
    (S : Submodule R M) (f : S →ₗ[R] E) :
    ∃ F : M →ₗ[R] E, F.comp S.subtype = f := by
  rcases Module.Injective.out S.subtype (Submodule.injective_subtype S) f with ⟨F, hF⟩
  exact ⟨F, LinearMap.ext hF⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- Factor a map `f : M →ₗ[R] E` vanishing on `ker d` through `d : M →ₗ[R] N` when `E` is injective. -/
private lemma factor_through_map {M N E : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup E] [Module R E] [Module.Injective R E]
    (d : M →ₗ[R] N) (f : M →ₗ[R] E) (hf : ∀ m, d m = 0 → f m = 0) :
    ∃ g : N →ₗ[R] E, g.comp d = f := by
  let S : Submodule R N := LinearMap.range d
  have hmem : ∀ y : S, ∃ m : M, d m = y.1 := fun y => y.2
  let g₀ : S →ₗ[R] E :=
    { toFun := fun y => f (Classical.choose (hmem y))
      map_add' := fun y₁ y₂ => by
        rw [← map_add f]
        have hsub : d (Classical.choose (hmem (y₁ + y₂)) -
            (Classical.choose (hmem y₁) + Classical.choose (hmem y₂))) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (hmem (y₁ + y₂)),
            Classical.choose_spec (hmem y₁), Classical.choose_spec (hmem y₂)]
          exact sub_self _
        exact eq_of_sub_eq_zero (by rw [← map_sub]; exact hf _ hsub)
      map_smul' := fun r y => by
        rw [← map_smul f]
        have hsub : d (Classical.choose (hmem (r • y)) - r • Classical.choose (hmem y)) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec (hmem (r • y)),
            Classical.choose_spec (hmem y)]
          exact sub_self _
        exact eq_of_sub_eq_zero (by rw [← map_sub]; exact hf _ hsub) }
  rcases extend_from_submodule R S g₀ with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  ext m
  have h1 : g (d m) = g₀ ⟨d m, ⟨m, rfl⟩⟩ := LinearMap.congr_fun hg ⟨d m, ⟨m, rfl⟩⟩
  rw [LinearMap.comp_apply, h1]
  simp only [g₀, LinearMap.coe_mk, AddHom.coe_mk]
  have hsub : d (Classical.choose (hmem ⟨d m, ⟨m, rfl⟩⟩) - m) = 0 := by
    rw [map_sub, Classical.choose_spec (hmem ⟨d m, ⟨m, rfl⟩⟩), sub_self]
  exact eq_of_sub_eq_zero (by rw [← map_sub]; exact hf _ hsub)

end InjectiveHelpers

/-! ### Part 1: `coaugCohom A n` is bijective -/

private theorem part1 (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (A : CochainComplexR R) (hfree : ∀ m : ℤ, Module.Free R (A.X m)) (n : ℤ) :
    Function.Bijective (coaugCohom A n) := by
  have : ∀ m : ℤ, Module.Free R (A.X m) := hfree
  constructor
  · -- Injective
    rw [injective_iff_map_eq_zero]
    intro q hq
    rcases Submodule.mkQ_surjective (LinearMap.range (homRCoboundaryMap A n)) q with ⟨c, rfl⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (LinearMap.range (homICoboundaryMap A n)).mkQ _ = 0 at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    rcases hq with ⟨⟨h, k⟩, hhk⟩
    have hval := congrArg HomICocycle.val hhk
    have h1 := congrArg Prod.fst hval
    have h2 := congrArg Prod.snd hval
    dsimp only [homICoboundaryMap, homIDiff, coaugCochain] at h1 h2
    rcases lift_projQ R k with ⟨kLift, hkLift⟩
    let h' : A.X (n + 1 + 1) →ₗ[R] FractionRing R := h + kLift.comp (A.d (n + 1 + 1))
    have hh' : (projQ R).comp h' = 0 := by
      ext x
      simp only [h', LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.zero_apply]
      have hk_x : projQ R (kLift (A.d (n + 1 + 1) x)) = k (A.d (n + 1 + 1) x) :=
        LinearMap.congr_fun hkLift (A.d (n + 1 + 1) x)
      rw [hk_x]
      exact LinearMap.congr_fun h2 x
    rcases pullback_inclR R h' hh' with ⟨u, hu⟩
    refine ⟨u, (HomRCocycle.mk.injEq _ _ _ _).mpr ?_⟩
    ext x
    apply inclR_injective R
    have h1x := LinearMap.congr_fun h1 x
    have hux : inclR R (u (A.d (n + 1) x)) = h' (A.d (n + 1) x) :=
      LinearMap.congr_fun hu (A.d (n + 1) x)
    simp only [homRDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
      LinearMap.comp_apply, map_neg]
    rw [hux]
    simp only [h', LinearMap.add_apply, LinearMap.comp_apply, A.d_comp_d (n + 1) x, map_zero,
      add_zero]
    exact h1x
  · -- Surjective
    intro q
    rcases Submodule.mkQ_surjective (LinearMap.range (homICoboundaryMap A n)) q with ⟨⟨⟨f, g⟩, hfg⟩, rfl⟩
    rcases lift_projQ R g with ⟨gLift, hgLift⟩
    let f' : A.X (n + 1) →ₗ[R] FractionRing R := f + gLift.comp (A.d (n + 1))
    have hf' : (projQ R).comp f' = 0 := by
      ext x
      simp only [f', LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.zero_apply]
      have hg_x : projQ R (gLift (A.d (n + 1) x)) = g (A.d (n + 1) x) :=
        LinearMap.congr_fun hgLift (A.d (n + 1) x)
      rw [hg_x]
      exact LinearMap.congr_fun (congrArg Prod.snd hfg) x
    rcases pullback_inclR R f' hf' with ⟨f₀, hf₀⟩
    have hf₀_coc : homRDiff A n f₀ = 0 := by
      ext x
      apply inclR_injective R
      have h1x := LinearMap.congr_fun (congrArg Prod.fst hfg) x
      have hf₀x : inclR R (f₀ (A.d n x)) = f' (A.d n x) := LinearMap.congr_fun hf₀ (A.d n x)
      simp only [homRDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
        LinearMap.comp_apply, LinearMap.zero_apply, map_neg, map_zero, neg_eq_zero]
      rw [hf₀x]
      simp only [f', LinearMap.add_apply, LinearMap.comp_apply, A.d_comp_d n x, map_zero, add_zero]
      simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
        LinearMap.comp_apply, Prod.fst_zero, LinearMap.zero_apply, neg_eq_zero] at h1x
      exact h1x
    refine ⟨(LinearMap.range (homRCoboundaryMap A n)).mkQ ⟨f₀, hf₀_coc⟩, ?_⟩
    change (LinearMap.range (homICoboundaryMap A n)).mkQ _ =
      (LinearMap.range (homICoboundaryMap A n)).mkQ ⟨(f, g), hfg⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨(-gLift, 0), (HomICocycle.mk.injEq _ _ _ _).mpr ?_⟩
    apply Prod.ext
    · ext x
      have hf₀x : inclR R (f₀ x) = f' x := LinearMap.congr_fun hf₀ x
      simp only [homIDiff, coaugCochain, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.neg_apply, LinearMap.comp_apply, neg_neg]
      change gLift (A.d (n + 1) x) = inclR R (f₀ x) + -f x
      rw [hf₀x]
      simp [f']
    · ext x
      have hg_x : projQ R (gLift x) = g x := LinearMap.congr_fun hgLift x
      simp only [homIDiff, coaugCochain, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply,
        add_zero, map_neg]
      change -projQ R (gLift x) = 0 + -g x
      rw [hg_x, zero_add]

/-! ### Part 2: `evalMap A n` is surjective -/

private theorem part2 (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (A : CochainComplexR R) (n : ℤ) :
    Function.Surjective (evalMap A n) := by
  have : Module.Injective R (FractionRing R) := fractionRing_injective R
  have : Module.Injective R (QModR R) := qModR_injective R
  intro φ
  let φZ : cocycles A (n + 1) →ₗ[R] FractionRing R :=
    (inclR R).comp (φ.comp (coboundaries A n).mkQ)
  rcases extend_from_submodule R (cocycles A (n + 1)) φZ with ⟨f, hf⟩
  have hf_cob : ∀ y : A.X n, f (A.d n y) = 0 := fun y => by
    have h1 := LinearMap.congr_fun hf (coboundaryIntoZ A n y)
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, φZ, Submodule.mkQ_apply] at h1
    have h2 : (Submodule.Quotient.mk (coboundaryIntoZ A n y) : Cohom A n) = 0 :=
      (Submodule.Quotient.mk_eq_zero (coboundaries A n)).mpr ⟨y, rfl⟩
    rw [h2, map_zero, map_zero] at h1
    exact h1
  have hpf_ker : ∀ z : A.X (n + 1), A.d (n + 1) z = 0 → (-(projQ R).comp f) z = 0 := fun z hz => by
    have h1 := LinearMap.congr_fun hf ⟨z, hz⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, φZ, LinearMap.neg_apply, neg_eq_zero] at h1 ⊢
    rw [h1]
    exact (Submodule.Quotient.mk_eq_zero (rSubQ R)).mpr ⟨_, rfl⟩
  rcases factor_through_map R (A.d (n + 1)) (-(projQ R).comp f) hpf_ker with ⟨g, hg⟩
  have hcoc : homIDiff A n (f, g) = 0 := by
    apply Prod.ext
    · ext y
      simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
        LinearMap.comp_apply, Prod.fst_zero, LinearMap.zero_apply, hf_cob y, neg_zero]
    · ext x
      have hgx := LinearMap.congr_fun hg x
      simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.comp_apply, Prod.snd_zero, LinearMap.zero_apply]
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hgx
      rw [hgx, add_neg_cancel]
  refine ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ ⟨(f, g), hcoc⟩, ?_⟩
  apply LinearMap.ext; intro q
  rcases Submodule.mkQ_surjective (coboundaries A n) q with ⟨z, rfl⟩
  apply inclR_injective R
  have h1 := LinearMap.congr_fun hf z
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, φZ] at h1
  have hspec : inclR R (evalMap A n ((LinearMap.range (homICoboundaryMap A n)).mkQ ⟨(f, g), hcoc⟩)
      ((coboundaries A n).mkQ z)) = f z.1 := by
    exact Classical.choose_spec (show ∃ r : R, inclR R r = f z.1 from ⟨φ ((coboundaries A n).mkQ z), h1.symm⟩)
  rw [hspec, h1]

/-! ### Part 3: Torsion pairing isomorphism `ψ` on `ker(evalMap A n)` -/

private lemma evalMap_ker_iff (R : Type) [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (c : HomICocycle A n) :
    (LinearMap.range (homICoboundaryMap A n)).mkQ c ∈ LinearMap.ker (evalMap A n) ↔
      ∀ z : A.X (n + 1), A.d (n + 1) z = 0 → c.1.1 z = 0 := by
  constructor
  · intro hker z hz
    rw [LinearMap.mem_ker] at hker
    have h0 := LinearMap.congr_fun hker ((coboundaries A n).mkQ ⟨z, hz⟩)
    change Classical.choose _ = 0 at h0
    have hspec := Classical.choose_spec (p := fun r : R => inclR R r = c.1.1 z)
    have hmem : ∃ r : R, inclR R r = c.1.1 z := by
      have h2 := LinearMap.congr_fun (congrArg Prod.snd c.2) z
      simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.zero_apply, Prod.snd_zero, hz, map_zero, add_zero] at h2
      exact (Submodule.Quotient.mk_eq_zero (rSubQ R)).mp h2
    have hspec' := hspec hmem
    rw [h0, map_zero] at hspec'
    exact hspec'.symm
  · intro hfz
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro q
    rcases Submodule.mkQ_surjective (coboundaries A n) q with ⟨z, rfl⟩
    apply IsFractionRing.injective R (FractionRing R)
    have hspec : inclR R (evalMap A n ((LinearMap.range (homICoboundaryMap A n)).mkQ c)
        ((coboundaries A n).mkQ z)) = c.1.1 z.1 := by
      exact Classical.choose_spec (show ∃ r : R, inclR R r = c.1.1 z.1 from
        ⟨0, by rw [map_zero, hfz z.1 z.2]⟩)
    change inclR R (evalMap A n ((LinearMap.range (homICoboundaryMap A n)).mkQ c)
        ((coboundaries A n).mkQ z)) = inclR R 0
    rw [hspec, map_zero, hfz z.1 z.2]

private lemma torsion_witness (R : Type) [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (w : cocycles A (n + 1 + 1))
    (htor : (coboundaries A (n + 1)).mkQ w ∈ TorsionCohom A (n + 1)) :
    ∃ (r : R) (x : A.X (n + 1)), r ≠ 0 ∧ r • w.1 = A.d (n + 1) x := by
  rcases htor with ⟨⟨r, hr⟩, hrm⟩
  have hr0 : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
  have h0 : (coboundaries A (n + 1)).mkQ (r • w) = 0 := by
    rw [map_smul]; exact hrm
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  rcases h0 with ⟨x, hx⟩
  exact ⟨r, x, hr0, (congrArg Subtype.val hx).symm⟩

private lemma pairing_well_defined_rx (R : Type) [CommRing R] [IsDomain R]
    (A : CochainComplexR R) (n : ℤ) (c : HomICocycle A n)
    (hfz : ∀ z : A.X (n + 1), A.d (n + 1) z = 0 → c.1.1 z = 0)
    (w : cocycles A (n + 1 + 1))
    {r₁ r₂ : R} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) {x₁ x₂ : A.X (n + 1)}
    (hx₁ : r₁ • w.1 = A.d (n + 1) x₁) (hx₂ : r₂ • w.1 = A.d (n + 1) x₂) :
    (algebraMap R (FractionRing R) r₁)⁻¹ * c.1.1 x₁ =
      (algebraMap R (FractionRing R) r₂)⁻¹ * c.1.1 x₂ := by
  have hz : A.d (n + 1) (r₂ • x₁ - r₁ • x₂) = 0 := by
    rw [map_sub, map_smul, map_smul, ← hx₁, ← hx₂, smul_comm, sub_self]
  have hfz0 := hfz _ hz
  rw [map_sub, map_smul, map_smul, sub_eq_zero] at hfz0
  have hr₁' : algebraMap R (FractionRing R) r₁ ≠ 0 := fun h =>
    hr₁ (IsFractionRing.injective R (FractionRing R) (by rw [map_zero]; exact h))
  have hr₂' : algebraMap R (FractionRing R) r₂ ≠ 0 := fun h =>
    hr₂ (IsFractionRing.injective R (FractionRing R) (by rw [map_zero]; exact h))
  simp only [Algebra.smul_def] at hfz0
  calc (algebraMap R (FractionRing R) r₁)⁻¹ * c.1.1 x₁
      = (algebraMap R (FractionRing R) r₁)⁻¹ *
          ((algebraMap R (FractionRing R) r₂)⁻¹ * (algebraMap R (FractionRing R) r₂ * c.1.1 x₁)) := by
          rw [inv_mul_cancel_left₀ hr₂']
    _ = (algebraMap R (FractionRing R) r₁)⁻¹ *
          ((algebraMap R (FractionRing R) r₂)⁻¹ * (algebraMap R (FractionRing R) r₁ * c.1.1 x₂)) := by
          rw [hfz0]
    _ = (algebraMap R (FractionRing R) r₂)⁻¹ * c.1.1 x₂ := by
          have : (algebraMap R (FractionRing R) r₁)⁻¹ *
              ((algebraMap R (FractionRing R) r₂)⁻¹ * (algebraMap R (FractionRing R) r₁ * c.1.1 x₂)) =
              ((algebraMap R (FractionRing R) r₁)⁻¹ * algebraMap R (FractionRing R) r₁) *
              ((algebraMap R (FractionRing R) r₂)⁻¹ * c.1.1 x₂) := by ring
          rw [this, inv_mul_cancel₀ hr₁', one_mul]

set_option maxHeartbeats 800000 in
private theorem part3 (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (A : CochainComplexR R) (n : ℤ) (hfin : Module.Finite R (Cohom A (n + 1))) :
    ∃ ψ : LinearMap.ker (evalMap A n) ≃ₗ[R] (TorsionCohom A (n + 1) →ₗ[R] QModR R),
      ∀ (c : HomICocycle A n)
        (hker : (LinearMap.range (homICoboundaryMap A n)).mkQ c ∈ LinearMap.ker (evalMap A n))
        (w : cocycles A (n + 1 + 1))
        (htor : (coboundaries A (n + 1)).mkQ w ∈ TorsionCohom A (n + 1))
        (r : R) (_ : r ≠ 0) (x : A.X (n + 1)),
        r • w.1 = A.d (n + 1) x →
        ψ ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩
          ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ =
          c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) := by
  have : Module.Injective R (FractionRing R) := fractionRing_injective R
  have : Module.Injective R (QModR R) := qModR_injective R
  -- First define the pairing on cocycles in ker(evalMap) and torsion classes
  let pairCoc : ∀ (c : HomICocycle A n),
      (∀ z : A.X (n + 1), A.d (n + 1) z = 0 → c.1.1 z = 0) →
      TorsionCohom A (n + 1) →ₗ[R] QModR R := fun c hfz =>
    let onRep : ∀ (t : TorsionCohom A (n + 1)), QModR R := fun t =>
      let w := Quotient.out t.1
      let wit := torsion_witness R A n w (by
        have hmk : (coboundaries A (n + 1)).mkQ w = t.1 := Quotient.out_eq t.1
        rw [hmk]; exact t.2)
      let r := Classical.choose wit
      let x := Classical.choose (Classical.choose_spec wit)
      c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x)
    have honRep_eq : ∀ (w : cocycles A (n + 1 + 1))
        (htor : (coboundaries A (n + 1)).mkQ w ∈ TorsionCohom A (n + 1))
        (r : R) (hr : r ≠ 0) (x : A.X (n + 1)), r • w.1 = A.d (n + 1) x →
        onRep ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ =
          c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) := by
      intro w htor r hr x hrx
      dsimp only [onRep]
      set w' := Quotient.out ((coboundaries A (n + 1)).mkQ w)
      have hw'_eq : (coboundaries A (n + 1)).mkQ w' = (coboundaries A (n + 1)).mkQ w :=
        Quotient.out_eq _
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hw'_eq
      rcases hw'_eq with ⟨y, hy⟩
      have hwy : w'.1 - w.1 = A.d (n + 1) y := (congrArg Subtype.val hy).symm
      have hw'_val : w'.1 = w.1 + A.d (n + 1) y := eq_add_of_sub_eq' hwy
      have hrx' : r • w'.1 = A.d (n + 1) (x + r • y) := by
        rw [hw'_val, smul_add, hrx, map_add, map_smul]
      set wit := torsion_witness R A n w' (by
        have hmk : (coboundaries A (n + 1)).mkQ w' = (coboundaries A (n + 1)).mkQ w :=
          Quotient.out_eq _
        rw [hmk]; exact htor)
      have hspec := Classical.choose_spec (Classical.choose_spec wit)
      rw [pairing_well_defined_rx R A n c hfz w' hspec.1 hr hspec.2 hrx']
      rw [hw'_val, map_add c.1.2, map_add c.1.1, map_smul c.1.1, mul_add, map_add (projQ R)]
      have hcancel : (algebraMap R (FractionRing R) r)⁻¹ * (r • c.1.1 y) = c.1.1 y := by
        have hr' : algebraMap R (FractionRing R) r ≠ 0 := fun h =>
          hr (inclR_injective R (by rw [map_zero (inclR R)]; exact h))
        rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]
      rw [hcancel]
      have hcoc_y := LinearMap.congr_fun (congrArg Prod.snd c.2) y
      simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.comp_apply, Prod.snd_zero, LinearMap.zero_apply] at hcoc_y
      calc c.1.2 w.1 + c.1.2 (A.d (n + 1) y) +
            (projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) + projQ R (c.1.1 y))
          = c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) +
            (projQ R (c.1.1 y) + c.1.2 (A.d (n + 1) y)) := by abel
        _ = c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) := by
            rw [hcoc_y, add_zero]
    { toFun := onRep
      map_add' := fun t₁ t₂ => by
        rcases t₁ with ⟨q₁, ht₁⟩
        rcases t₂ with ⟨q₂, ht₂⟩
        rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q₁ with ⟨w₁, rfl⟩
        rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q₂ with ⟨w₂, rfl⟩
        rcases torsion_witness R A n w₁ ht₁ with ⟨r₁, x₁, hr₁, hrx₁⟩
        rcases torsion_witness R A n w₂ ht₂ with ⟨r₂, x₂, hr₂, hrx₂⟩
        have hr12 : r₁ * r₂ ≠ 0 := mul_ne_zero hr₁ hr₂
        have hrx12 : (r₁ * r₂) • (w₁ + w₂).1 = A.d (n + 1) (r₂ • x₁ + r₁ • x₂) := by
          change (r₁ * r₂) • (w₁.1 + w₂.1) = _
          rw [smul_add, map_add, map_smul, map_smul, ← hrx₁, ← hrx₂, mul_smul, mul_smul,
            smul_comm r₁ r₂ w₁.1]
        have ht12 : (coboundaries A (n + 1)).mkQ (w₁ + w₂) ∈ TorsionCohom A (n + 1) := by
          rw [map_add]; exact (TorsionCohom A (n + 1)).add_mem ht₁ ht₂
        have hsum_eq : (⟨(coboundaries A (n + 1)).mkQ w₁, ht₁⟩ : TorsionCohom A (n + 1)) +
            ⟨(coboundaries A (n + 1)).mkQ w₂, ht₂⟩ =
            ⟨(coboundaries A (n + 1)).mkQ (w₁ + w₂), ht12⟩ := by
          apply Subtype.ext; exact (map_add (coboundaries A (n + 1)).mkQ w₁ w₂).symm
        rw [hsum_eq,
          honRep_eq (w₁ + w₂) ht12 (r₁ * r₂) hr12 (r₂ • x₁ + r₁ • x₂) hrx12,
          honRep_eq w₁ ht₁ r₁ hr₁ x₁ hrx₁,
          honRep_eq w₂ ht₂ r₂ hr₂ x₂ hrx₂]
        have hr₁' : algebraMap R (FractionRing R) r₁ ≠ 0 := fun h =>
          hr₁ (inclR_injective R (by rw [map_zero (inclR R)]; exact h))
        have hr₂' : algebraMap R (FractionRing R) r₂ ≠ 0 := fun h =>
          hr₂ (inclR_injective R (by rw [map_zero (inclR R)]; exact h))
        have hfrac : (algebraMap R (FractionRing R) (r₁ * r₂))⁻¹ *
              c.1.1 (r₂ • x₁ + r₁ • x₂) =
            (algebraMap R (FractionRing R) r₁)⁻¹ * c.1.1 x₁ +
              (algebraMap R (FractionRing R) r₂)⁻¹ * c.1.1 x₂ := by
          rw [map_add, map_smul, map_smul, map_mul, mul_inv, mul_add]
          simp only [Algebra.smul_def]
          congr 1
          · calc (algebraMap R (FractionRing R) r₁)⁻¹ * (algebraMap R (FractionRing R) r₂)⁻¹ *
                  (algebraMap R (FractionRing R) r₂ * c.1.1 x₁)
                = ((algebraMap R (FractionRing R) r₂)⁻¹ * algebraMap R (FractionRing R) r₂) *
                  ((algebraMap R (FractionRing R) r₁)⁻¹ * c.1.1 x₁) := by ring
              _ = (algebraMap R (FractionRing R) r₁)⁻¹ * c.1.1 x₁ := by
                  rw [inv_mul_cancel₀ hr₂', one_mul]
          · calc (algebraMap R (FractionRing R) r₁)⁻¹ * (algebraMap R (FractionRing R) r₂)⁻¹ *
                  (algebraMap R (FractionRing R) r₁ * c.1.1 x₂)
                = ((algebraMap R (FractionRing R) r₁)⁻¹ * algebraMap R (FractionRing R) r₁) *
                  ((algebraMap R (FractionRing R) r₂)⁻¹ * c.1.1 x₂) := by ring
              _ = (algebraMap R (FractionRing R) r₂)⁻¹ * c.1.1 x₂ := by
                  rw [inv_mul_cancel₀ hr₁', one_mul]
        rw [hfrac, map_add (projQ R)]
        change c.1.2 (w₁.1 + w₂.1) + _ = _
        rw [map_add c.1.2]
        abel
      map_smul' := fun a t => by
        rcases t with ⟨q, ht⟩
        rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q with ⟨w, rfl⟩
        rcases torsion_witness R A n w ht with ⟨r, x, hr, hrx⟩
        have hrx' : r • (a • w).1 = A.d (n + 1) (a • x) := by
          change r • (a • w.1) = _
          rw [smul_comm, hrx, map_smul]
        have hta : (coboundaries A (n + 1)).mkQ (a • w) ∈ TorsionCohom A (n + 1) := by
          rw [map_smul]; exact (TorsionCohom A (n + 1)).smul_mem a ht
        have hsmul_eq : a • (⟨(coboundaries A (n + 1)).mkQ w, ht⟩ : TorsionCohom A (n + 1)) =
            ⟨(coboundaries A (n + 1)).mkQ (a • w), hta⟩ := by
          apply Subtype.ext; exact (map_smul (coboundaries A (n + 1)).mkQ a w).symm
        rw [hsmul_eq, honRep_eq (a • w) hta r hr (a • x) hrx', honRep_eq w ht r hr x hrx]
        simp only [RingHom.id_apply, smul_add, ← map_smul (projQ R)]
        change c.1.2 (a • w.1) + _ = _
        rw [map_smul c.1.2, map_smul c.1.1, mul_smul_comm] }
  have hpairCoc_eval : ∀ (c : HomICocycle A n)
      (hfz : ∀ z : A.X (n + 1), A.d (n + 1) z = 0 → c.1.1 z = 0)
      (w : cocycles A (n + 1 + 1))
      (htor : (coboundaries A (n + 1)).mkQ w ∈ TorsionCohom A (n + 1))
      (r : R) (hr : r ≠ 0) (x : A.X (n + 1)),
      r • w.1 = A.d (n + 1) x →
      pairCoc c hfz ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ =
        c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) := by
    intro c hfz w htor r hr x hrx
    dsimp only [pairCoc, LinearMap.coe_mk, AddHom.coe_mk]
    set w' := Quotient.out ((coboundaries A (n + 1)).mkQ w)
    have hw'_eq : (coboundaries A (n + 1)).mkQ w' = (coboundaries A (n + 1)).mkQ w :=
      Quotient.out_eq _
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hw'_eq
    rcases hw'_eq with ⟨y, hy⟩
    have hw'_val : w'.1 = w.1 + A.d (n + 1) y := eq_add_of_sub_eq' (congrArg Subtype.val hy).symm
    have hrx' : r • w'.1 = A.d (n + 1) (x + r • y) := by
      rw [hw'_val, smul_add, hrx, map_add, map_smul]
    set wit := torsion_witness R A n w' (by
      have hmk : (coboundaries A (n + 1)).mkQ w' = (coboundaries A (n + 1)).mkQ w :=
        Quotient.out_eq _
      rw [hmk]; exact htor)
    have hspec := Classical.choose_spec (Classical.choose_spec wit)
    rw [pairing_well_defined_rx R A n c hfz w' hspec.1 hr hspec.2 hrx']
    rw [hw'_val, map_add c.1.2, map_add c.1.1, map_smul c.1.1, mul_add, map_add (projQ R)]
    have hcancel : (algebraMap R (FractionRing R) r)⁻¹ * (r • c.1.1 y) = c.1.1 y := by
      have hr' : algebraMap R (FractionRing R) r ≠ 0 := fun h =>
        hr (inclR_injective R (by rw [map_zero (inclR R)]; exact h))
      rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]
    rw [hcancel]
    have hcoc_y := LinearMap.congr_fun (congrArg Prod.snd c.2) y
    simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.comp_apply, Prod.snd_zero, LinearMap.zero_apply] at hcoc_y
    calc c.1.2 w.1 + c.1.2 (A.d (n + 1) y) +
          (projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) + projQ R (c.1.1 y))
        = c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) +
          (projQ R (c.1.1 y) + c.1.2 (A.d (n + 1) y)) := by abel
      _ = c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x) := by
          rw [hcoc_y, add_zero]
  -- Descend pairCoc to ker(evalMap A n)
  let ψFun : LinearMap.ker (evalMap A n) → (TorsionCohom A (n + 1) →ₗ[R] QModR R) := fun q =>
    let c := Quotient.out q.1
    have hfz : ∀ z : A.X (n + 1), A.d (n + 1) z = 0 → c.1.1 z = 0 := by
      rw [← evalMap_ker_iff R A n c]
      have hmk : (LinearMap.range (homICoboundaryMap A n)).mkQ c = q.1 := Quotient.out_eq q.1
      rw [hmk]; exact q.2
    pairCoc c hfz
  have hψFun_eq : ∀ (c : HomICocycle A n)
      (hker : (LinearMap.range (homICoboundaryMap A n)).mkQ c ∈ LinearMap.ker (evalMap A n)),
      ψFun ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩ =
        pairCoc c ((evalMap_ker_iff R A n c).mp hker) := by
    intro c hker
    dsimp only [ψFun]
    set c' := Quotient.out ((LinearMap.range (homICoboundaryMap A n)).mkQ c)
    have hc'_eq : (LinearMap.range (homICoboundaryMap A n)).mkQ c' =
        (LinearMap.range (homICoboundaryMap A n)).mkQ c := Quotient.out_eq _
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hc'_eq
    rcases hc'_eq with ⟨⟨h, k⟩, hhk⟩
    have hval := congrArg HomICocycle.val hhk
    apply LinearMap.ext; rintro ⟨q, htor⟩
    rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q with ⟨w, rfl⟩
    rcases torsion_witness R A n w htor with ⟨r, x, hr, hrx⟩
    have hker' : (LinearMap.range (homICoboundaryMap A n)).mkQ c' ∈ LinearMap.ker (evalMap A n) := by
      have hmk : (LinearMap.range (homICoboundaryMap A n)).mkQ c' =
          (LinearMap.range (homICoboundaryMap A n)).mkQ c := Quotient.out_eq _
      rw [hmk]; exact hker
    rw [hpairCoc_eval c' ((evalMap_ker_iff R A n c').mp hker') w htor r hr x hrx,
      hpairCoc_eval c ((evalMap_ker_iff R A n c).mp hker) w htor r hr x hrx]
    have h1x : c'.1.1 x = c.1.1 x - h (A.d (n + 1) x) := by
      have := LinearMap.congr_fun (congrArg Prod.fst hval) x
      simp only [homICoboundaryMap, homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
        LinearMap.comp_apply] at this
      exact eq_add_of_sub_eq' this.symm |>.trans (by abel)
    have h2w : c'.1.2 w.1 = c.1.2 w.1 + projQ R (h w.1) := by
      have := LinearMap.congr_fun (congrArg Prod.snd hval) w.1
      have hw2 : A.d (n + 1 + 1) w.1 = 0 := w.2
      simp only [homICoboundaryMap, homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.comp_apply] at this
      rw [hw2, map_zero, add_zero] at this
      have hsub_val : (c' - c).1.2 w.1 = c'.1.2 w.1 - c.1.2 w.1 := by
        rw [sub_eq_add_neg]; change c'.1.2 w.1 + -c.1.2 w.1 = _; rw [← sub_eq_add_neg]
      rw [hsub_val] at this
      exact (eq_add_of_sub_eq this.symm).trans (add_comm _ _)
    rw [h1x, h2w, ← hrx, map_smul h, mul_sub, map_sub (projQ R)]
    have hcancel : (algebraMap R (FractionRing R) r)⁻¹ * (r • h w.1) = h w.1 := by
      have hr' : algebraMap R (FractionRing R) r ≠ 0 := fun h0 =>
        hr (inclR_injective R (by rw [map_zero (inclR R)]; exact h0))
      rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]
    rw [hcancel]
    abel
  let ψLin : LinearMap.ker (evalMap A n) →ₗ[R] (TorsionCohom A (n + 1) →ₗ[R] QModR R) :=
    { toFun := ψFun
      map_add' := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ => by
        rcases Submodule.mkQ_surjective (LinearMap.range (homICoboundaryMap A n)) q₁ with ⟨c₁, rfl⟩
        rcases Submodule.mkQ_surjective (LinearMap.range (homICoboundaryMap A n)) q₂ with ⟨c₂, rfl⟩
        have h12 : (LinearMap.range (homICoboundaryMap A n)).mkQ (c₁ + c₂) ∈
            LinearMap.ker (evalMap A n) := by
          rw [map_add]; exact (LinearMap.ker (evalMap A n)).add_mem h₁ h₂
        have hadd : (⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c₁, h₁⟩ : LinearMap.ker (evalMap A n)) +
            ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c₂, h₂⟩ =
            ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ (c₁ + c₂), h12⟩ := by
          apply Subtype.ext; exact (map_add _ c₁ c₂).symm
        rw [hadd, hψFun_eq (c₁ + c₂) h12, hψFun_eq c₁ h₁, hψFun_eq c₂ h₂]
        apply LinearMap.ext; rintro ⟨q, htor⟩
        rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q with ⟨w, rfl⟩
        rcases torsion_witness R A n w htor with ⟨r, x, hr, hrx⟩
        rw [hpairCoc_eval (c₁ + c₂) ((evalMap_ker_iff R A n (c₁ + c₂)).mp h12) w htor r hr x hrx,
          LinearMap.add_apply,
          hpairCoc_eval c₁ ((evalMap_ker_iff R A n c₁).mp h₁) w htor r hr x hrx,
          hpairCoc_eval c₂ ((evalMap_ker_iff R A n c₂).mp h₂) w htor r hr x hrx]
        change (c₁.1.2 w.1 + c₂.1.2 w.1) +
          projQ R ((algebraMap R (FractionRing R) r)⁻¹ * (c₁.1.1 x + c₂.1.1 x)) = _
        rw [mul_add, map_add (projQ R)]
        abel
      map_smul' := fun a ⟨q, h⟩ => by
        rcases Submodule.mkQ_surjective (LinearMap.range (homICoboundaryMap A n)) q with ⟨c, rfl⟩
        have ha : (LinearMap.range (homICoboundaryMap A n)).mkQ (a • c) ∈
            LinearMap.ker (evalMap A n) := by
          rw [map_smul]; exact (LinearMap.ker (evalMap A n)).smul_mem a h
        have hsmul : a • (⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, h⟩ :
            LinearMap.ker (evalMap A n)) =
            ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ (a • c), ha⟩ := by
          apply Subtype.ext; exact (map_smul _ a c).symm
        rw [hsmul, hψFun_eq (a • c) ha, hψFun_eq c h]
        apply LinearMap.ext; rintro ⟨q', htor⟩
        rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q' with ⟨w, rfl⟩
        rcases torsion_witness R A n w htor with ⟨r, x, hr, hrx⟩
        rw [hpairCoc_eval (a • c) ((evalMap_ker_iff R A n (a • c)).mp ha) w htor r hr x hrx,
          LinearMap.smul_apply,
          hpairCoc_eval c ((evalMap_ker_iff R A n c).mp h) w htor r hr x hrx]
        simp only [RingHom.id_apply, smul_add, ← map_smul (projQ R)]
        change a • c.1.2 w.1 + projQ R ((algebraMap R (FractionRing R) r)⁻¹ * (a • c.1.1 x)) = _
        rw [mul_smul_comm] }
  have hψ_bij : Function.Bijective ψLin := by
    constructor
    · -- Injective
      rw [injective_iff_map_eq_zero]
      rintro ⟨q, hker⟩ h0
      rcases Submodule.mkQ_surjective (LinearMap.range (homICoboundaryMap A n)) q with ⟨c, rfl⟩
      apply Subtype.ext
      change (LinearMap.range (homICoboundaryMap A n)).mkQ c = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hfz := (evalMap_ker_iff R A n c).mp hker
      -- Factor -c.1.1 through d^{n+1} to get h : A^{n+2} → Q with h ∘ d^{n+1} = -c.1.1
      rcases factor_through_map R (A.d (n + 1)) (-c.1.1)
        (fun z hz => by simp [hfz z hz]) with ⟨h, hh⟩
      let g' : A.X (n + 1 + 1) →ₗ[R] QModR R := c.1.2 - (projQ R).comp h
      have hg'_cob : ∀ x : A.X (n + 1), g' (A.d (n + 1) x) = 0 := fun x => by
        simp only [g', LinearMap.sub_apply, LinearMap.comp_apply]
        have hhx : h (A.d (n + 1) x) = -c.1.1 x := LinearMap.congr_fun hh x
        rw [hhx, map_neg, sub_neg_eq_add]
        have hcoc := LinearMap.congr_fun (congrArg Prod.snd c.2) x
        simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          LinearMap.comp_apply, Prod.snd_zero, LinearMap.zero_apply] at hcoc
        rw [add_comm]; exact hcoc
      -- g' induces ḡ : Cohom A (n + 1) →ₗ[R] QModR R
      let gBar : Cohom A (n + 1) →ₗ[R] QModR R :=
        Submodule.liftQ (coboundaries A (n + 1)) (g'.comp (cocycles A (n + 1 + 1)).subtype)
          (by rintro w ⟨x, rfl⟩; exact hg'_cob x)
      -- gBar vanishes on TorsionCohom A (n + 1) because ψLin ⟨[c], hker⟩ = 0
      have hgBar_tor : ∀ t : TorsionCohom A (n + 1), gBar t.1 = 0 := by
        rintro ⟨q', htor⟩
        rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q' with ⟨w, rfl⟩
        rcases torsion_witness R A n w htor with ⟨r, x, hr, hrx⟩
        have hψ0 : ψLin ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩
            ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ = 0 := by rw [h0]; rfl
        change ψFun _ _ = 0 at hψ0
        rw [hψFun_eq c hker, hpairCoc_eval c hfz w htor r hr x hrx] at hψ0
        change g' w.1 = 0
        simp only [g', LinearMap.sub_apply, LinearMap.comp_apply]
        have hhw : h w.1 = -(algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x := by
          have hr' : algebraMap R (FractionRing R) r ≠ 0 := fun h' =>
            hr (inclR_injective R (by rw [map_zero (inclR R)]; exact h'))
          have h1 : r • h w.1 = -c.1.1 x := by
            rw [← map_smul h, hrx]
            exact LinearMap.congr_fun hh x
          calc h w.1 = (algebraMap R (FractionRing R) r)⁻¹ * (r • h w.1) := by
                rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]
            _ = (algebraMap R (FractionRing R) r)⁻¹ * (-c.1.1 x) := by rw [h1]
            _ = -(algebraMap R (FractionRing R) r)⁻¹ * c.1.1 x := by ring
        rw [hhw, neg_mul, map_neg, sub_neg_eq_add]
        exact hψ0
      -- Factor gBar through Cohom A (n + 1) ⧸ Submodule.torsion R (Cohom A (n + 1)), which is f.g. torsion-free hence free
      let QTF := Cohom A (n + 1) ⧸ Submodule.torsion R (Cohom A (n + 1))
      let gTF : QTF →ₗ[R] QModR R :=
        Submodule.liftQ (Submodule.torsion R (Cohom A (n + 1))) gBar (fun q hq => hgBar_tor ⟨q, hq⟩)
      have : Module.Finite R QTF := Module.Finite.quotient R (Submodule.torsion R (Cohom A (n + 1)))
      have : Module.Free R QTF := Module.free_of_finite_type_torsion_free'
      rcases Module.projective_lifting_property (projQ R) gTF (projQ_surjective R) with ⟨uTF, huTF⟩
      let uZ : cocycles A (n + 1 + 1) →ₗ[R] FractionRing R :=
        uTF.comp ((Submodule.torsion R (Cohom A (n + 1))).mkQ.comp (coboundaries A (n + 1)).mkQ)
      rcases extend_from_submodule R (cocycles A (n + 1 + 1)) uZ with ⟨u, hu⟩
      have hu_cob : ∀ x : A.X (n + 1), u (A.d (n + 1) x) = 0 := fun x => by
        have h1 := LinearMap.congr_fun hu (coboundaryIntoZ A (n + 1) x)
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, uZ, Submodule.mkQ_apply] at h1
        have h2 : (Submodule.Quotient.mk (coboundaryIntoZ A (n + 1) x) : Cohom A (n + 1)) = 0 :=
          (Submodule.Quotient.mk_eq_zero (coboundaries A (n + 1))).mpr ⟨x, rfl⟩
        rw [h2, Submodule.Quotient.mk_zero, map_zero] at h1
        exact h1
      have hg'_u_ker : ∀ w : A.X (n + 1 + 1), A.d (n + 1 + 1) w = 0 →
          (g' - (projQ R).comp u) w = 0 := fun w hw => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
        have h1 := LinearMap.congr_fun hu ⟨w, hw⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, uZ] at h1
        rw [h1]
        have h2 := LinearMap.congr_fun huTF
          ((TorsionCohom A (n + 1)).mkQ ((coboundaries A (n + 1)).mkQ ⟨w, hw⟩))
        exact h2.symm
      rcases factor_through_map R (A.d (n + 1 + 1)) (g' - (projQ R).comp u) hg'_u_ker with ⟨k, hk⟩
      refine ⟨(h + u, k), (HomICocycle.mk.injEq _ _ _ _).mpr ?_⟩
      apply Prod.ext
      · ext x
        have hhx := LinearMap.congr_fun hh x
        simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.add_apply, hu_cob x, add_zero]
        simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hhx
        rw [hhx, neg_neg]
      · ext w
        have hkw := LinearMap.congr_fun hk w
        simp only [homIDiff, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, LinearMap.comp_apply, map_add]
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, g'] at hkw
        rw [hkw]
        abel
    · -- Surjective
      intro η
      rcases extend_from_submodule R (TorsionCohom A (n + 1)) η with ⟨ηH, hηH⟩
      let ηZ : cocycles A (n + 1 + 1) →ₗ[R] QModR R := ηH.comp (coboundaries A (n + 1)).mkQ
      rcases extend_from_submodule R (cocycles A (n + 1 + 1)) ηZ with ⟨g, hg⟩
      have hg_cob : ∀ x : A.X (n + 1), g (A.d (n + 1) x) = 0 := fun x => by
        have h1 := LinearMap.congr_fun hg (coboundaryIntoZ A (n + 1) x)
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, ηZ, Submodule.mkQ_apply] at h1
        have h2 : (Submodule.Quotient.mk (coboundaryIntoZ A (n + 1) x) : Cohom A (n + 1)) = 0 :=
          (Submodule.Quotient.mk_eq_zero (coboundaries A (n + 1))).mpr ⟨x, rfl⟩
        rw [h2, map_zero] at h1
        exact h1
      have hcoc : homIDiff A n (0, g) = 0 := by
        apply Prod.ext
        · ext x; simp [homIDiff]
        · ext x; simp [homIDiff, hg_cob x]
      let c : HomICocycle A n := ⟨(0, g), hcoc⟩
      have hker : (LinearMap.range (homICoboundaryMap A n)).mkQ c ∈ LinearMap.ker (evalMap A n) :=
        (evalMap_ker_iff R A n c).mpr fun _ _ => rfl
      refine ⟨⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩, ?_⟩
      apply LinearMap.ext; rintro ⟨q, htor⟩
      rcases Submodule.mkQ_surjective (coboundaries A (n + 1)) q with ⟨w, rfl⟩
      rcases torsion_witness R A n w htor with ⟨r, x, hr, hrx⟩
      have hψc : ψLin ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩ =
          pairCoc c ((evalMap_ker_iff R A n c).mp hker) := hψFun_eq c hker
      rw [hψc, hpairCoc_eval c ((evalMap_ker_iff R A n c).mp hker) w htor r hr x hrx]
      simp only [c, LinearMap.zero_apply, mul_zero, map_zero, add_zero]
      have h1 := LinearMap.congr_fun hg w
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, ηZ] at h1
      rw [h1]
      exact LinearMap.congr_fun hηH ⟨(coboundaries A (n + 1)).mkQ w, htor⟩
  refine ⟨LinearEquiv.ofBijective ψLin hψ_bij, ?_⟩
  intro c hker w htor r hr x hrx
  change ψFun ⟨(LinearMap.range (homICoboundaryMap A n)).mkQ c, hker⟩
    ⟨(coboundaries A (n + 1)).mkQ w, htor⟩ = _
  rw [hψFun_eq c hker, hpairCoc_eval c ((evalMap_ker_iff R A n c).mp hker) w htor r hr x hrx]

/-! ### Part 4: Splitting when `Cohom A n` and `Cohom A (n + 1)` are finitely generated -/

private lemma dual_free_of_finite (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Projective R (M →ₗ[R] R) := by
  let QTF := M ⧸ Submodule.torsion R M
  have : Module.Finite R QTF := Module.Finite.quotient R (Submodule.torsion R M)
  have : Module.Free R QTF := Module.free_of_finite_type_torsion_free'
  -- Every f : M →ₗ[R] R vanishes on Submodule.torsion R M
  let e : (QTF →ₗ[R] R) ≃ₗ[R] (M →ₗ[R] R) :=
    { toFun := fun g => g.comp (Submodule.torsion R M).mkQ
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl
      invFun := fun f => Submodule.liftQ (Submodule.torsion R M) f (by
        rintro m ⟨⟨r, hr⟩, hrm⟩
        have hr0 : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
        change r • m = 0 at hrm
        have h1 : r • f m = 0 := by rw [← map_smul, hrm, map_zero]
        exact (mul_eq_zero.mp h1).resolve_left hr0)
      left_inv := fun g => by ext m; rfl
      right_inv := fun f => by ext m; rfl }
  let b := Module.Free.chooseBasis R QTF
  have : Finite (Module.Free.ChooseBasisIndex R QTF) := Module.Finite.finite_basis b
  let : Fintype (Module.Free.ChooseBasisIndex R QTF) := Fintype.ofFinite _
  let eDual : (Module.Free.ChooseBasisIndex R QTF → R) ≃ₗ[R] (QTF →ₗ[R] R) :=
    { toFun := fun v => b.constr R v
      map_add' := fun v₁ v₂ => by
        apply b.ext; intro i; simp
      map_smul' := fun r v => by
        apply b.ext; intro i; simp
      invFun := fun f i => f (b i)
      left_inv := fun v => by ext i; simp
      right_inv := fun f => by apply b.ext; intro i; simp }
  have : Module.Free R (QTF →ₗ[R] R) := Module.Free.of_equiv eDual
  exact Module.Projective.of_equiv e

private theorem part4 (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (A : CochainComplexR R) (hfree : ∀ m : ℤ, Module.Free R (A.X m)) (n : ℤ)
    (hfin0 : Module.Finite R (Cohom A n)) (hfin1 : Module.Finite R (Cohom A (n + 1))) :
    Nonempty (HomRCohom A n ≃ₗ[R]
      (Cohom A n →ₗ[R] R) × (TorsionCohom A (n + 1) →ₗ[R] QModR R)) := by
  have : Module.Finite R (Cohom A n) := hfin0
  have : Module.Projective R (Cohom A n →ₗ[R] R) := dual_free_of_finite R (Cohom A n)
  rcases Module.projective_lifting_property (evalMap A n) LinearMap.id (part2 R A n) with
    ⟨sec, hsec⟩
  let eSplit : HomICohom A n ≃ₗ[R] (Cohom A n →ₗ[R] R) × LinearMap.ker (evalMap A n) :=
    { toFun := fun x =>
        (evalMap A n x, ⟨x - sec (evalMap A n x), by
          rw [LinearMap.mem_ker, map_sub]
          have h1 : evalMap A n (sec (evalMap A n x)) = evalMap A n x :=
            LinearMap.congr_fun hsec (evalMap A n x)
          rw [h1, sub_self]⟩)
      map_add' := fun x y => by
        apply Prod.ext
        · exact map_add (evalMap A n) x y
        · apply Subtype.ext
          change x + y - sec (evalMap A n (x + y)) =
            (x - sec (evalMap A n x)) + (y - sec (evalMap A n y))
          rw [map_add, map_add]; abel
      map_smul' := fun r x => by
        apply Prod.ext
        · exact map_smul (evalMap A n) r x
        · apply Subtype.ext
          change r • x - sec (evalMap A n (r • x)) = r • (x - sec (evalMap A n x))
          rw [map_smul, map_smul, smul_sub]
      invFun := fun p => sec p.1 + p.2.1
      left_inv := fun x => by simp
      right_inv := fun ⟨φ, ⟨k, hk⟩⟩ => by
        apply Prod.ext
        · simp only [map_add, LinearMap.mem_ker.mp hk, add_zero]
          exact LinearMap.congr_fun hsec φ
        · apply Subtype.ext
          have h1 : evalMap A n (sec φ + k) = φ := by
            rw [map_add, LinearMap.mem_ker.mp hk, add_zero]
            exact LinearMap.congr_fun hsec φ
          simp [h1] }
  rcases part3 R A n hfin1 with ⟨ψ, _⟩
  let e1 : HomRCohom A n ≃ₗ[R] HomICohom A n :=
    LinearEquiv.ofBijective (coaugCohom A n) (part1 R A hfree n)
  exact ⟨e1.trans (eSplit.trans (LinearEquiv.prodCongr (LinearEquiv.refl R _) ψ))⟩

end OMA_mo_74097_Proof

theorem OMA.solution : type_of% @OMA.S_mo_74097.main :=
  fun R _ _ _ A hfree n =>
    ⟨OMA_mo_74097_Proof.part1 R A hfree n,
     OMA_mo_74097_Proof.part2 R A n,
     OMA_mo_74097_Proof.part3 R A n,
     OMA_mo_74097_Proof.part4 R A hfree n⟩
