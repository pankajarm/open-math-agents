import OMAStatements.S_mo_365605_c2
import Mathlib

namespace MO365605
open CategoryTheory Limits AlgebraicGeometry Topology OMA.S_mo_365605_c2

/-! ### A quasi-finite separated morphism is finite over a nonempty open -/

lemma ann_of_minimal {A : Type} [CommRing A] {p : Ideal A} (hp : p ∈ minimalPrimes A) {x : A} (hx : x ∈ p) :
    ∃ y, y ∉ p ∧ ∃ n : ℕ, y * x ^ n = 0 := by
  by_contra hcon
  push Not at hcon
  have hpp : p.IsPrime := hp.1.1
  have hdis : Disjoint ((⊥ : Ideal A) : Set A) (p.primeCompl ⊔ Submonoid.powers x : Submonoid A) := by
    rw [Set.disjoint_left]
    intro a ha hM
    obtain ⟨y, hy, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hM
    exact hcon y hy n ha
  obtain ⟨P, hP, -, hPd⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
  have hle : P ≤ p := by
    intro a ha
    by_contra h
    exact Set.disjoint_left.1 hPd ha (Submonoid.mem_sup_left h)
  exact Set.disjoint_left.1 hPd (hp.2 ⟨hP, bot_le⟩ hle hx) (Submonoid.mem_sup_right ⟨1, by simp⟩)

/-- a minimal point lies in every dense quasi-compact open -/
lemma min_mem {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] [IsDominant j] (z : Y)
    (hz : ∀ y, y ⤳ z → y = z) : z ∈ Set.range j := by
  obtain ⟨R, g, hg, q, rfl⟩ := Y.exists_Spec_apply_eq z
  have hgo : IsOpenEmbedding g := g.isOpenEmbedding
  have hjo : IsOpenEmbedding j := j.isOpenEmbedding
  have hmin : q.asIdeal ∈ minimalPrimes R := by
    refine ⟨⟨q.2, bot_le⟩, fun I hI hle => ?_⟩
    have h1 : (⟨I, hI.1⟩ : PrimeSpectrum R) ⤳ q := (PrimeSpectrum.le_iff_specializes _ _).1 hle
    have h2 := hgo.injective (hz _ (h1.map hgo.continuous))
    exact (congrArg PrimeSpectrum.asIdeal h2).ge
  -- the trace of the open set on the chart is quasi-compact
  have hWc : IsCompact (g ⁻¹' Set.range j) := by
    rw [hgo.isInducing.isCompact_iff, Set.image_preimage_eq_inter_range, ← Set.image_preimage_eq_range_inter]
    have h1 : IsCompact (Set.range g) := isCompact_range hgo.continuous
    exact (j.isSpectralMap.isCompact_preimage_of_isOpen hgo.isOpen_range h1).image hjo.continuous
  have hWo : IsOpen (g ⁻¹' Set.range j) := hjo.isOpen_range.preimage hgo.continuous
  obtain ⟨t, ht⟩ := PrimeSpectrum.isCompact_isOpen_iff.1 ⟨hWc, hWo⟩
  by_contra hcon
  have hqt : ∀ a ∈ t, a ∈ q.asIdeal := by
    intro a ha
    by_contra h
    apply hcon
    have : q ∈ g ⁻¹' Set.range j := by
      rw [← ht]; intro h'; exact h (h' ha)
    exact this
  choose! y hy n hn using fun a (ha : a ∈ t) => ann_of_minimal hmin (hqt a ha)
  let y' := ∏ a ∈ t, y a
  have hy' : y' ∉ q.asIdeal := by
    intro h
    obtain ⟨a, ha, h⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.2)).1 h
    exact hy a ha h
  have hne : (g '' (PrimeSpectrum.basicOpen y' : Set (PrimeSpectrum R))).Nonempty := ⟨_, q, hy', rfl⟩
  have hop : IsOpen (g '' (PrimeSpectrum.basicOpen y' : Set (PrimeSpectrum R))) :=
    hgo.isOpenMap _ (PrimeSpectrum.basicOpen y').2
  obtain ⟨_, ⟨p, hp, rfl⟩, hpj⟩ := j.denseRange.inter_open_nonempty _ hop hne
  have hpW : p ∈ g ⁻¹' Set.range j := hpj
  rw [← ht] at hpW
  apply hpW
  intro a ha
  have h1 : y a ∉ p.asIdeal := fun h => hp (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem y ha) h)
  have h2 : y a * a ^ n a ∈ p.asIdeal := by rw [hn a ha]; exact zero_mem _
  exact p.2.mem_of_pow_mem _ ((p.2.mem_or_mem h2).resolve_left h1)


/-- no specializations in the fibres of an integral morphism -/
lemma incomp {N X : Scheme.{0}} (p : N ⟶ X) [IsIntegralHom p] {c z : N} (h : c ⤳ z) (hp : p c = p z) : c = z := by
  obtain ⟨A, g, hg, a, ha⟩ := X.exists_Spec_apply_eq (p z)
  have ha : g a = p z := ha
  obtain ⟨c', hc1, hc2⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := g) c a (hp.trans ha.symm)
  obtain ⟨z', hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := g) z a ha.symm
  have hoe : IsOpenEmbedding (pullback.fst p g) := (pullback.fst p g).isOpenEmbedding
  have hs : c' ⤳ z' := by rw [← hoe.isInducing.specializes_iff, hc1, hz1]; exact h
  have : IsIntegralHom (pullback.snd p g) := inferInstance
  have haff : IsAffine (pullback p g) := isAffine_of_isAffineHom (pullback.snd p g)
  let i := (pullback p g).isoSpec
  let q := i.inv ≫ pullback.snd p g
  have hq : IsIntegralHom q := inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective q
  rw [← hφ, IsIntegralHom.SpecMap_iff] at hq
  have hci : i.inv (i.hom c') = c' := by rw [← Scheme.Hom.comp_apply]; simp
  have hzi : i.inv (i.hom z') = z' := by rw [← Scheme.Hom.comp_apply]; simp
  have e1 : Spec.map φ (i.hom c') = Spec.map φ (i.hom z') := by
    rw [hφ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hci, hzi, hc2, hz2]
  have hs' : i.hom c' ⤳ i.hom z' := hs.map i.hom.continuous
  have hle := (PrimeSpectrum.le_iff_specializes _ _).2 hs'
  have key : i.hom c' = i.hom z' := by
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have pr1 : (i.hom c').asIdeal.IsPrime := (i.hom c').2
    have pr2 : (i.hom z').asIdeal.IsPrime := (i.hom z').2
    algebraize [φ.hom]
    have := Ideal.IsIntegral.comap_lt_comap (R := A) (I := (i.hom c').asIdeal) (J := (i.hom z').asIdeal) hlt
    exact this.ne (congrArg PrimeSpectrum.asIdeal e1)
  have : c' = z' := by rw [← hci, ← hzi, key]
  rw [← hc1, ← hz1, this]

lemma exists_min (X : Scheme.{0}) [Nonempty X] : ∃ η : X, ∀ y, y ⤳ η → y = η := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hi : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hc : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hi hc
  refine ⟨η, fun y hy => ?_⟩
  have h1 : irreducibleComponent x ⊆ closure {y} := by rw [← hη]; exact hy.closure_subset
  have h2 : closure {y} = irreducibleComponent x := by
    refine Set.Subset.antisymm ?_ h1
    exact (irreducibleComponent_mem_irreducibleComponents x).2 isIrreducible_singleton.closure h1
  have h3 : η ⤳ y := by
    rw [specializes_iff_mem_closure, hη, ← h2]; exact subset_closure rfl
  exact (hy.antisymm h3).eq

lemma exists_lift {Y : Scheme.{0}} (U : Y.Opens) (y : Y) (hy : y ∈ U) : ∃ m : (U : Scheme.{0}), U.ι m = y :=
  ⟨⟨y, hy⟩, rfl⟩

lemma fin_of_factor {R N X : Scheme.{0}} (j : R ⟶ N) (p : N ⟶ X) [IsOpenImmersion j] [IsIntegralHom p]
    [LocallyOfFiniteType (j ≫ p)] (V : X.Opens) (h : ∀ n, p n ∈ V → n ∈ Set.range j) : IsFinite ((j ≫ p) ∣_ V) := by
  have hsurj : Surjective (j ∣_ (p ⁻¹ᵁ V)) := by
    constructor
    intro n
    obtain ⟨r, hr⟩ := h ((p ⁻¹ᵁ V).ι n) n.2
    have hr' : r ∈ j ⁻¹ᵁ (p ⁻¹ᵁ V) := by
      change j r ∈ p ⁻¹ᵁ V
      rw [hr]; exact n.2
    obtain ⟨m, hm⟩ := exists_lift (j ⁻¹ᵁ (p ⁻¹ᵁ V)) r hr'
    refine ⟨m, (p ⁻¹ᵁ V).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply, hm]
    exact hr
  have hiso : IsIso (j ∣_ (p ⁻¹ᵁ V)) := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsurj⟩
  have h2 : IsIntegralHom (p ∣_ V) := inferInstance
  have h1 : IsIntegralHom (j ∣_ (p ⁻¹ᵁ V)) := inferInstance
  have h3 : IsIntegralHom ((j ≫ p) ∣_ V) := by
    rw [morphismRestrict_comp]; exact MorphismProperty.comp_mem @IsIntegralHom _ _ h1 h2
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨h3, inferInstance⟩

lemma generic_finite {R X : Scheme.{0}} (f : R ⟶ X) [LocallyQuasiFinite f] [LocallyOfFiniteType f] [IsSeparated f]
    [QuasiCompact f] [Nonempty X] : ∃ V : X.Opens, (V : Set X).Nonempty ∧ IsFinite (f ∣_ V) := by
  obtain ⟨η, hη⟩ := exists_min X
  let j := f.toNormalization
  let p := f.fromNormalization
  have hjo : IsOpenImmersion j := inferInstance
  have hjd : IsDominant j := inferInstance
  have hjq : QuasiCompact j := inferInstance
  have hpi : IsIntegralHom p := inferInstance
  have hjp : j ≫ p = f := f.toNormalization_fromNormalization
  have hcl : IsClosed (p '' (Set.range j)ᶜ) := p.isClosedMap _ j.isOpenEmbedding.isOpen_range.isClosed_compl
  let V : X.Opens := ⟨(p '' (Set.range j)ᶜ)ᶜ, hcl.isOpen_compl⟩
  refine ⟨V, ⟨η, ?_⟩, ?_⟩
  · rintro ⟨z, hz, hzη⟩
    refine hz (min_mem j z fun c hc => ?_)
    have h1 : p c = η := hη _ (hzη ▸ hc.map p.continuous)
    exact incomp p hc (h1.trans hzη.symm)
  · have hl : LocallyOfFiniteType (j ≫ p) := by rw [hjp]; infer_instance
    have := fin_of_factor j p V fun n hn => by
      by_contra h
      exact hn ⟨n, h, rfl⟩
    rwa [hjp] at this


/-- base change of a restriction -/
lemma pb {R X T P : Scheme.{0}} (s : R ⟶ X) (U : X.Opens) (c : T ⟶ (U : Scheme)) (k : T ⟶ X) (hk : c ≫ U.ι = k)
    {p₁ : P ⟶ R} {p₂ : P ⟶ T} (h2 : IsPullback p₁ p₂ s k) :
    ∃ l : P ⟶ (s ⁻¹ᵁ U : Scheme), IsPullback l p₂ (s ∣_ U) c := by
  subst hk
  have h1 := (isPullback_morphismRestrict s U).flip
  exact ⟨h1.lift p₁ (p₂ ≫ c) (by rw [h2.w, Category.assoc]),
    IsPullback.of_right (by rw [h1.lift_fst]; exact h2) (h1.lift_snd _ _ _) h1⟩

lemma lqf_of_etale {X Y : Scheme.{0}} (f : X ⟶ Y) (hf : Etale f) : LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  have h := hf.etale_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  have : Algebra.QuasiFinite Γ(Y, U) Γ(X, V) := inferInstance
  exact this

lemma gen {P : MorphismProperty Scheme.{0}} [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    [IsZariskiLocalAtTarget P] : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := inferInstance

/-! ### The groupoid -/
section grpd
variable (𝒢 : EtaleGroupoid)

lemma t_eq : 𝒢.t = 𝒢.inv ≫ 𝒢.s := 𝒢.inv_s.symm

lemma inv_inv_iso : IsIso 𝒢.inv := by
  have key : 𝒢.inv ≫ 𝒢.inv = 𝟙 _ := by
    have h1 : 𝒢.inv ≫ 𝒢.t = 𝟙 _ ≫ 𝒢.s := by rw [𝒢.inv_t, Category.id_comp]
    have h2 : (𝒢.inv ≫ 𝒢.inv) ≫ 𝒢.t = 𝒢.inv ≫ 𝒢.s := by rw [Category.assoc, 𝒢.inv_t]
    have a := 𝒢.inv_mul 𝒢.inv h2
    have b := 𝒢.inv_mul (𝟙 𝒢.R) (by rw [Category.id_comp, h1])
    -- inv inv = inv inv * (inv * 1) = (inv inv * inv) * 1 = 1
    have c1 : 𝒢.mul 𝒢.inv (𝟙 _) h1 = 𝒢.t ≫ 𝒢.one := by
      have : 𝒢.mul (𝟙 𝒢.R ≫ 𝒢.inv) (𝟙 _) (by rw [Category.id_comp, h1]) = 𝒢.t ≫ 𝒢.one := by
        rw [b, Category.id_comp]
      simpa only [Category.id_comp] using this
    have c2 := 𝒢.mul_assoc (𝒢.inv ≫ 𝒢.inv) 𝒢.inv (𝟙 _) h2 h1
      (by rw [𝒢.mul_t, 𝒢.inv_t, Category.id_comp]) (by rw [𝒢.mul_s, h2])
    have c3 : 𝒢.mul (𝒢.mul (𝒢.inv ≫ 𝒢.inv) 𝒢.inv h2) (𝟙 _) (by rw [𝒢.mul_t, 𝒢.inv_t, Category.id_comp]) = 𝟙 _ := by
      have h5 := 𝒢.one_mul (𝟙 𝒢.R) (by rw [Category.assoc, Category.assoc, 𝒢.one_t, Category.comp_id])
      have h6 : 𝒢.mul (𝒢.inv ≫ 𝒢.inv) 𝒢.inv h2 = 𝟙 _ ≫ 𝒢.s ≫ 𝒢.one := by
        rw [a, ← Category.assoc, 𝒢.inv_t, Category.id_comp]
      simp only [h6]; exact h5
    have c4 : 𝒢.mul (𝒢.inv ≫ 𝒢.inv) (𝒢.mul 𝒢.inv (𝟙 _) h1) (by rw [𝒢.mul_s, h2]) = 𝒢.inv ≫ 𝒢.inv := by
      have h5 := 𝒢.mul_one (𝒢.inv ≫ 𝒢.inv) (by simp only [Category.assoc, 𝒢.one_s, Category.comp_id])
      have h6 : 𝒢.mul 𝒢.inv (𝟙 _) h1 = (𝒢.inv ≫ 𝒢.inv) ≫ 𝒢.t ≫ 𝒢.one := by
        rw [c1, ← Category.assoc _ 𝒢.t, Category.assoc 𝒢.inv, 𝒢.inv_t, 𝒢.inv_s]
      simp only [h6]; exact h5
    rw [← c4, ← c2, c3]
  exact ⟨𝒢.inv, key, key⟩

/-- translation: the pullbacks of `s` along `g ≫ s` and along `g ≫ t` are isomorphic over `T` -/
lemma translate {T : Scheme.{0}} (g : T ⟶ 𝒢.R) :
    ∃ e : pullback 𝒢.s (g ≫ 𝒢.s) ≅ pullback 𝒢.s (g ≫ 𝒢.t), e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  let p := pullback.fst 𝒢.s (g ≫ 𝒢.s)
  let q := pullback.snd 𝒢.s (g ≫ 𝒢.s)
  let p' := pullback.fst 𝒢.s (g ≫ 𝒢.t)
  let q' := pullback.snd 𝒢.s (g ≫ 𝒢.t)
  have hp : p ≫ 𝒢.s = q ≫ g ≫ 𝒢.s := pullback.condition
  have hp' : p' ≫ 𝒢.s = q' ≫ g ≫ 𝒢.t := pullback.condition
  have h1 : ((q ≫ g) ≫ 𝒢.inv) ≫ 𝒢.t = p ≫ 𝒢.s := by rw [Category.assoc, 𝒢.inv_t, Category.assoc, hp]
  have h2 : (q' ≫ g) ≫ 𝒢.t = p' ≫ 𝒢.s := by rw [Category.assoc, hp']
  let F : pullback 𝒢.s (g ≫ 𝒢.s) ⟶ pullback 𝒢.s (g ≫ 𝒢.t) :=
    pullback.lift (𝒢.mul ((q ≫ g) ≫ 𝒢.inv) p h1) q (by rw [𝒢.mul_s, Category.assoc, 𝒢.inv_s, Category.assoc])
  let K : pullback 𝒢.s (g ≫ 𝒢.t) ⟶ pullback 𝒢.s (g ≫ 𝒢.s) :=
    pullback.lift (𝒢.mul (q' ≫ g) p' h2) q' (by rw [𝒢.mul_s, Category.assoc])
  have Fp : F ≫ p' = 𝒢.mul ((q ≫ g) ≫ 𝒢.inv) p h1 := pullback.lift_fst _ _ _
  have Fq : F ≫ q' = q := pullback.lift_snd _ _ _
  have Kp : K ≫ p = 𝒢.mul (q' ≫ g) p' h2 := pullback.lift_fst _ _ _
  have Kq : K ≫ q = q' := pullback.lift_snd _ _ _
  refine ⟨⟨F, K, ?_, ?_⟩, Fq⟩
  · apply pullback.hom_ext
    · change (F ≫ K) ≫ p = 𝟙 _ ≫ p
      have e0 : F ≫ q' ≫ g = q ≫ g := by rw [← Category.assoc, Fq]
      have i1 : (q ≫ g) ≫ 𝒢.t = 𝒢.mul ((q ≫ g) ≫ 𝒢.inv) p h1 ≫ 𝒢.s := by rw [𝒢.mul_s, Category.assoc _ 𝒢.inv, 𝒢.inv_s]
      have i2 : (q ≫ g) ≫ 𝒢.t = ((q ≫ g) ≫ 𝒢.inv) ≫ 𝒢.s := by rw [Category.assoc _ 𝒢.inv, 𝒢.inv_s]
      have e1 : (F ≫ K) ≫ p = 𝒢.mul (q ≫ g) (𝒢.mul ((q ≫ g) ≫ 𝒢.inv) p h1) i1 := by
        rw [Category.assoc, Kp, 𝒢.mul_natural F _ _ h2 (by rw [e0, Fp]; exact i1)]
        simp only [e0, Fp]
      have e2 := 𝒢.mul_assoc (q ≫ g) ((q ≫ g) ≫ 𝒢.inv) p i2 h1 (by rw [𝒢.mul_t, h1]) i1
      have e3 := 𝒢.mul_inv (q ≫ g) i2
      have e4 : (q ≫ g) ≫ 𝒢.s ≫ 𝒢.one = p ≫ 𝒢.s ≫ 𝒢.one := by
        rw [← Category.assoc, ← Category.assoc p, hp, Category.assoc q]
      rw [e1, ← e2, Category.id_comp]
      simp only [e3, e4]
      exact 𝒢.one_mul p (by rw [Category.assoc, Category.assoc, 𝒢.one_t, Category.comp_id])
    · change (F ≫ K) ≫ q = 𝟙 _ ≫ q
      rw [Category.assoc, Kq, Fq, Category.id_comp]
  · apply pullback.hom_ext
    · change (K ≫ F) ≫ p' = 𝟙 _ ≫ p'
      have e0 : K ≫ (q ≫ g) ≫ 𝒢.inv = (q' ≫ g) ≫ 𝒢.inv := by rw [← Category.assoc, ← Category.assoc, Kq]
      have i1 : ((q' ≫ g) ≫ 𝒢.inv) ≫ 𝒢.t = 𝒢.mul (q' ≫ g) p' h2 ≫ 𝒢.s := by rw [𝒢.mul_s, Category.assoc _ 𝒢.inv, 𝒢.inv_t]
      have i2 : ((q' ≫ g) ≫ 𝒢.inv) ≫ 𝒢.t = (q' ≫ g) ≫ 𝒢.s := by rw [Category.assoc _ 𝒢.inv, 𝒢.inv_t]
      have e1 : (K ≫ F) ≫ p' = 𝒢.mul ((q' ≫ g) ≫ 𝒢.inv) (𝒢.mul (q' ≫ g) p' h2) i1 := by
        rw [Category.assoc, Fp, 𝒢.mul_natural K _ _ h1 (by rw [e0, Kp]; exact i1)]
        simp only [e0, Kp]
      have e2 := 𝒢.mul_assoc ((q' ≫ g) ≫ 𝒢.inv) (q' ≫ g) p' i2 h2 (by rw [𝒢.mul_t, h2]) i1
      have e3 := 𝒢.inv_mul (q' ≫ g) i2
      have e4 : (q' ≫ g) ≫ 𝒢.t ≫ 𝒢.one = p' ≫ 𝒢.s ≫ 𝒢.one := by
        rw [← Category.assoc, ← Category.assoc p', hp', Category.assoc q']
      rw [e1, ← e2, Category.id_comp]
      simp only [e3, e4]
      exact 𝒢.one_mul p' (by rw [Category.assoc, Category.assoc, 𝒢.one_t, Category.comp_id])
    · change (K ≫ F) ≫ q' = 𝟙 _ ≫ q'
      rw [Category.assoc, Fq, Kq, Category.id_comp]

/-- if `s` is over `O` the map `x ↦` rank `d` and finite, the same holds over the saturation of `O` -/
lemma saturate (O : 𝒢.X.Opens) (hfin : IsFinite (𝒢.s ∣_ O)) (d : ℕ) (hd : ∀ x : O, (𝒢.s ∣_ O).finrank x = d)
    (W : 𝒢.X.Opens) (hW : (W : Set 𝒢.X) = 𝒢.t '' (𝒢.s ⁻¹' O)) :
    IsFinite (𝒢.s ∣_ W) ∧ ∀ x : W, (𝒢.s ∣_ W).finrank x = d := by
  have := 𝒢.etale
  have := 𝒢.separated
  have := 𝒢.quasiCompact
  have := inv_inv_iso 𝒢
  have ht : Etale 𝒢.t := by rw [t_eq]; infer_instance
  let T : 𝒢.R.Opens := 𝒢.s ⁻¹ᵁ O
  let g : (T : Scheme) ⟶ 𝒢.R := T.ι
  let a : (T : Scheme) ⟶ O := 𝒢.s ∣_ O
  have ha : a ≫ O.ι = g ≫ 𝒢.s := morphismRestrict_ι _ _
  have hmem : ∀ τ : T, (g ≫ 𝒢.t) τ ∈ W := by
    intro τ
    change (g ≫ 𝒢.t) τ ∈ (W : Set 𝒢.X)
    rw [hW]
    exact ⟨g τ, τ.2, (Scheme.Hom.comp_apply _ _ _).symm⟩
  let b : (T : Scheme) ⟶ W := IsOpenImmersion.lift W.ι (g ≫ 𝒢.t) (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨τ, rfl⟩; exact hmem τ)
  have hb : b ≫ W.ι = g ≫ 𝒢.t := IsOpenImmersion.lift_fac _ _ _
  have hbs : Surjective b := by
    constructor
    intro w
    have hw : (W.ι w) ∈ (W : Set 𝒢.X) := w.2
    rw [hW] at hw
    obtain ⟨r, hr, hrw⟩ := hw
    obtain ⟨m, hm⟩ := exists_lift T r hr
    refine ⟨m, W.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hb, Scheme.Hom.comp_apply, hm]
    exact hrw
  have hbe : Etale b := by
    have : Etale (b ≫ W.ι) := by rw [hb]; infer_instance
    exact Etale.of_comp b W.ι
  -- both pullbacks
  obtain ⟨l₁, P₁⟩ := pb 𝒢.s O a (g ≫ 𝒢.s) ha (IsPullback.of_hasPullback _ _)
  obtain ⟨l₂, P₂⟩ := pb 𝒢.s W b (g ≫ 𝒢.t) hb (IsPullback.of_hasPullback _ _)
  obtain ⟨e, he⟩ := translate 𝒢 g
  have f1 : IsFinite (pullback.snd 𝒢.s (g ≫ 𝒢.s)) := MorphismProperty.of_isPullback (P := @IsFinite) P₁ hfin
  have f2 : IsFinite (pullback.snd 𝒢.s (g ≫ 𝒢.t)) := by
    have : pullback.snd 𝒢.s (g ≫ 𝒢.t) = e.inv ≫ pullback.snd 𝒢.s (g ≫ 𝒢.s) := by rw [← he]; simp
    rw [this]; infer_instance
  have hg : MorphismProperty.DescendsAlong (@UniversallyClosed)
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := gen
  have uc : UniversallyClosed (𝒢.s ∣_ W) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) P₂.flip ⟨⟨hbs, inferInstance⟩, inferInstance⟩ inferInstance
  have := lqf_of_etale 𝒢.s inferInstance
  have pr : IsProper (𝒢.s ∣_ W) := ⟨⟩
  have fW : IsFinite (𝒢.s ∣_ W) := IsFinite.of_isProper_of_locallyQuasiFinite _
  refine ⟨fW, fun w => ?_⟩
  obtain ⟨τ, rfl⟩ := hbs.surj w
  have r1 := Scheme.Hom.finrank_of_isPullback _ _ _ _ P₁ τ
  have r2 := Scheme.Hom.finrank_of_isPullback _ _ _ _ P₂ τ
  have r3 : (pullback.snd 𝒢.s (g ≫ 𝒢.s)).finrank τ = (pullback.snd 𝒢.s (g ≫ 𝒢.t)).finrank τ := by
    rw [← he, Scheme.Hom.finrank_comp_left_of_isIso]
  rw [← r2, ← r3, r1]; exact hd _

lemma invariant (O W : 𝒢.X.Opens) (hW : (W : Set 𝒢.X) = 𝒢.t '' (𝒢.s ⁻¹' O)) : 𝒢.s ⁻¹ᵁ W = 𝒢.t ⁻¹ᵁ W := by
  have key : ∀ x : 𝒢.R, 𝒢.s x ∈ (W : Set 𝒢.X) → 𝒢.t x ∈ (W : Set 𝒢.X) := by
    intro x hx
    rw [hW] at hx ⊢
    obtain ⟨r, hr, hrx⟩ := hx
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := 𝒢.t) (g := 𝒢.s) r x hrx
    have hc : pullback.fst 𝒢.t 𝒢.s ≫ 𝒢.t = pullback.snd 𝒢.t 𝒢.s ≫ 𝒢.s := pullback.condition
    refine ⟨𝒢.mul _ _ hc z, ?_, ?_⟩
    · change 𝒢.s (𝒢.mul _ _ hc z) ∈ (O : Set 𝒢.X)
      rw [← Scheme.Hom.comp_apply, 𝒢.mul_s, Scheme.Hom.comp_apply, hz1]; exact hr
    · rw [← Scheme.Hom.comp_apply, 𝒢.mul_t, Scheme.Hom.comp_apply, hz2]
  apply TopologicalSpace.Opens.ext
  ext x
  refine ⟨key x, fun hx => ?_⟩
  have h1 := key (𝒢.inv x) (by rw [← Scheme.Hom.comp_apply, 𝒢.inv_s]; exact hx)
  rw [← Scheme.Hom.comp_apply, 𝒢.inv_t] at h1
  exact h1

end grpd

end MO365605

open AlgebraicGeometry CategoryTheory OMA.S_mo_365605_c2 MO365605 in
theorem OMA.solution : type_of% @OMA.S_mo_365605_c2.main := by
  intro 𝒢 hne
  have := 𝒢.etale
  have := 𝒢.separated
  have := 𝒢.quasiCompact
  have := inv_inv_iso 𝒢
  have ht : Etale 𝒢.t := by rw [t_eq]; infer_instance
  have := lqf_of_etale 𝒢.s inferInstance
  obtain ⟨V, ⟨x, hx⟩, hV⟩ := generic_finite 𝒢.s
  have hlc : IsLocallyConstant (𝒢.s ∣_ V).finrank := Scheme.Hom.isLocallyConstant_finrank _
  obtain ⟨v, hv⟩ := exists_lift V x hx
  set d := (𝒢.s ∣_ V).finrank v with hd
  let O' : (V : Scheme).Opens := ⟨{y | (𝒢.s ∣_ V).finrank y = d}, hlc.isOpen_fiber d⟩
  let O : 𝒢.X.Opens := V.ι ''ᵁ O'
  have hOV : O ≤ V := by
    rintro _ ⟨y, -, rfl⟩; exact y.2
  have hxO : x ∈ O := ⟨v, rfl, hv⟩
  obtain ⟨l, hl⟩ := pb 𝒢.s V (𝒢.X.homOfLE hOV) O.ι (Scheme.homOfLE_ι _ _) (isPullback_morphismRestrict 𝒢.s O).flip
  have fO : IsFinite (𝒢.s ∣_ O) := MorphismProperty.of_isPullback (P := @IsFinite) hl hV
  have rO : ∀ y : (O : Scheme.{0}), (𝒢.s ∣_ O).finrank y = d := by
    intro y
    have h1 := Scheme.Hom.finrank_of_isPullback _ _ _ _ hl y
    refine h1.trans ?_
    obtain ⟨y', hy', hyy⟩ := (y.2 : O.ι y ∈ O)
    have h2 : 𝒢.X.homOfLE hOV y = y' := by
      apply V.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      exact hyy.symm
    rw [h2]; exact hy'
  let W : 𝒢.X.Opens := ⟨𝒢.t '' (𝒢.s ⁻¹' O), 𝒢.t.isOpenMap _ (O.2.preimage 𝒢.s.continuous)⟩
  have hs1 : 𝒢.s (𝒢.one x) = x := by rw [← Scheme.Hom.comp_apply, 𝒢.one_s]; rfl
  have ht1 : 𝒢.t (𝒢.one x) = x := by rw [← Scheme.Hom.comp_apply, 𝒢.one_t]; rfl
  obtain ⟨fW, rW⟩ := saturate 𝒢 O fO d rO W rfl
  refine ⟨W, d, ⟨x, 𝒢.one x, ?_, ht1⟩, ?_, invariant 𝒢 O W rfl, fW, inferInstance, rW⟩
  · change 𝒢.s (𝒢.one x) ∈ (O : Set 𝒢.X)
    rw [hs1]; exact hxO
  · obtain ⟨m, hm⟩ := exists_lift (𝒢.s ⁻¹ᵁ V) (𝒢.one x) (by change 𝒢.s (𝒢.one x) ∈ (V : Set 𝒢.X); rw [hs1]; exact hx)
    have h1 : (𝒢.s ∣_ V) m = v := by
      apply V.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply, hm, hs1, hv]
    rw [hd, ← h1]
    exact Scheme.Hom.one_le_finrank_map _ m
