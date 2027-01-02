import OMAStatements.S_mo_116352_c2

/-!
Proof of `mo-116352-c2` (both questions of MathOverflow 116352).

Credit: @pankajarm; conjunct (i) reuses the proof from `proofs/mo-116352.lean` by @unbowedgod
(pull request 131582).

For conjunct (ii), let `A = k[x_0, ..., x_N] / I_{s-1}` and `B = k[x_0, ..., x_N] / I_s` be the
graded coordinate rings of `X_{s-1} = Proj A` and `X_s = Proj B`, with closed immersion
`i : X_s ⟶ X_{s-1}` induced by the surjective graded quotient map `π : A →+*ᵍ B`.
1. Since `fs ++ [f]` is a regular sequence, the image `fbar ∈ A_d` of `f` is a homogeneous
   non-zerodivisor in `A` generating `ker π`. Multiplication by `fbar` therefore yields a kernel
   cone `𝒪_{X_{s-1}}(-d) ⟶ 𝒪_{X_{s-1}}` of `𝒪_{X_{s-1}} ⟶ i_* 𝒪_{X_s}` in `X_{s-1}.Modules`,
   hence an isomorphism `𝒪_{X_{s-1}}(-d) ≅ ℐ = idealSheaf i`.
2. Using the standard affine open cover `D_+(x_j)` (`j : Fin (N + 1)`) of `X_s` and the
   corresponding trivializations `1 / x_j^d` of `𝒪(-d)` with transition cocycles `(x_l / x_j)^d`,
   we establish a bijection `(𝒪_{X_s}(-d) ⟶ G) ≃ (𝒪_{X_{s-1}}(-d) ⟶ i_* G)` for every
   `G : X_s.Modules`, yielding `i^* 𝒪_{X_{s-1}}(-d) ≅ 𝒪_{X_s}(-d)` via the `i^* ⊣ i_*` adjunction.
3. Combining (1) and (2) gives `𝒞_{X_s/X_{s-1}} = i^* ℐ ≅ i^* 𝒪_{X_{s-1}}(-d) ≅ 𝒪_{X_s}(-d)`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite RingTheory.Sequence
open AlgebraicGeometry ProjectiveSpectrum OMA.S_mo_116352_c2

namespace OMA.P_mo_116352_c2

section Helpers

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (ℬ : ℕ → τ) [GradedRing ℬ]

private lemma structureMap_app_apply {Z Y : Scheme.{u}} (i : Z ⟶ Y) (U : (Opens Y)ᵒᵖ)
    (s : (SheafOfModules.unit Y.ringCatSheaf).val.obj U) :
    (structureMap i).val.app U s = (i.app U.unop).hom s := by
  change (i.app U.unop).hom s * 1 = (i.app U.unop).hom s
  exact mul_one _

private lemma sheafHom_naturality_apply {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {U V : Opens X} (g : V ⟶ U) (m : Γ(M, U)) :
    φ.app V (M.presheaf.map g.op m) = N.presheaf.map g.op (φ.app U m) :=
  congrArg (fun f => f m) (congrArg ModuleCat.Hom.hom (φ.val.naturality g.op))

/-- Every point of `Proj 𝒜` avoids some homogeneous element of positive degree. -/
private lemma exists_homog_pos_notMem (x : ProjectiveSpectrum 𝒜) :
    ∃ m > 0, ∃ t : 𝒜 m, t.1 ∉ x.asHomogeneousIdeal := by
  classical
  by_contra h
  push Not at h
  refine x.not_irrelevant_le fun a ha => ?_
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  refine x.asHomogeneousIdeal.toIdeal.sum_mem fun k hk => ?_
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : DirectSum.decompose 𝒜 a 0 = 0 := by
      simpa [HomogeneousIdeal.mem_irrelevant_iff] using ha
    simp [h0]
  · exact h k (Nat.pos_of_ne_zero hk0) (DirectSum.decompose 𝒜 a k)

/-- Multiplication by a homogeneous element `fbar ∈ 𝒜 d` maps `twistAtPrime 𝒜 d x` into
`HomogeneousLocalization.AtPrime 𝒜 x`. -/
private noncomputable def mulHomogAtPrime (d : ℕ) (fbar : A) (hfbar : fbar ∈ 𝒜 d)
    (x : ProjectiveSpectrum.top 𝒜) (z : twistAtPrime 𝒜 d x) :
    HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal := by
  let i := Classical.choose z.2
  let h1 := Classical.choose_spec z.2
  let r : 𝒜 i := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let s : 𝒜 (i + d) := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let hs : s.1 ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := Classical.choose h3
  have hfr : fbar * r.1 ∈ 𝒜 (i + d) := by
    have := SetLike.mul_mem_graded hfbar r.2
    rwa [Nat.add_comm] at this
  exact HomogeneousLocalization.mk ⟨i + d, ⟨fbar * r.1, hfr⟩, s, hs⟩

private lemma val_mulHomogAtPrime (d : ℕ) (fbar : A) (hfbar : fbar ∈ 𝒜 d)
    (x : ProjectiveSpectrum.top 𝒜) (z : twistAtPrime 𝒜 d x) :
    (mulHomogAtPrime 𝒜 d fbar hfbar x z).val = Localization.mk fbar 1 * z.1 := by
  dsimp [mulHomogAtPrime]
  have hz : z.1 = Localization.mk
      (Classical.choose (Classical.choose_spec z.2)).1
      ⟨(Classical.choose (Classical.choose_spec (Classical.choose_spec z.2))).1,
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec z.2)))⟩ :=
    Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec z.2)))
  conv_rhs => rw [hz]
  rw [Localization.mk_mul, one_mul]

private lemma mulHomogAtPrime_injective (d : ℕ) (fbar : A) (hfbar : fbar ∈ 𝒜 d)
    (hreg : IsSMulRegular A fbar) (x : ProjectiveSpectrum.top 𝒜) :
    Function.Injective (mulHomogAtPrime 𝒜 d fbar hfbar x) := by
  intro z₁ z₂ h
  apply Subtype.ext
  have hv : Localization.mk fbar 1 * z₁.1 = Localization.mk fbar 1 * z₂.1 := by
    have := congrArg HomogeneousLocalization.val h
    rwa [val_mulHomogAtPrime, val_mulHomogAtPrime] at this
  rcases z₁.2 with ⟨i₁, r₁, s₁, hs₁, hz₁⟩
  rcases z₂.2 with ⟨i₂, r₂, s₂, hs₂, hz₂⟩
  rw [hz₁, hz₂] at hv ⊢
  rw [Localization.mk_mul, Localization.mk_mul, one_mul, one_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  rcases hv with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  dsimp only at hc ⊢
  apply hreg
  change fbar * (c.1 * (s₂.1 * r₁.1)) = fbar * (c.1 * (s₁.1 * r₂.1))
  calc
    fbar * (c.1 * (s₂.1 * r₁.1)) = c.1 * (s₂.1 * (fbar * r₁.1)) := by ring
    _ = c.1 * (s₁.1 * (fbar * r₂.1)) := hc
    _ = fbar * (c.1 * (s₁.1 * r₂.1)) := by ring

/-- Multiplication by `fbar ∈ 𝒜 d` as a morphism `𝒪_{Proj 𝒜}(-d) ⟶ 𝒪_{Proj 𝒜}` in
`(Proj 𝒜).Modules`. -/
private noncomputable def mulHomogSheafHom (d : ℕ) (fbar : A) (hfbar : fbar ∈ 𝒜 d) :
    negTwistingSheaf 𝒜 d ⟶ SheafOfModules.unit (AlgebraicGeometry.Proj 𝒜).ringCatSheaf where
  val :=
    { app := fun U =>
        letI : AddCommGroup ((negTwistingSheafInType 𝒜 d).obj.obj U) :=
          negTwistingAddCommGroup 𝒜 d U
        letI : Module ((AlgebraicGeometry.Proj 𝒜).ringCatSheaf.obj.obj U)
            ((negTwistingSheafInType 𝒜 d).obj.obj U) :=
          negTwistingModule 𝒜 d U
        ModuleCat.ofHom
          (X := (negTwistingPresheaf 𝒜 d).obj U)
          (Y := (PresheafOfModules.unit (AlgebraicGeometry.Proj 𝒜).ringCatSheaf.obj).obj U)
          { toFun := fun t =>
              ⟨fun x => mulHomogAtPrime 𝒜 d fbar hfbar x.1 (t.1 x), by
                intro x
                rcases t.2 x with ⟨V, hxV, iV, i, r, s, hs, ht⟩
                have hfr : fbar * r.1 ∈ 𝒜 (i + d) := by
                  have := SetLike.mul_mem_graded hfbar r.2
                  rwa [Nat.add_comm] at this
                refine ⟨V, hxV, iV, i + d, ⟨fbar * r.1, hfr⟩, s, hs, fun y => ?_⟩
                apply HomogeneousLocalization.val_injective
                change (mulHomogAtPrime 𝒜 d fbar hfbar y.1 (t.1 (iV y))).val = _
                rw [val_mulHomogAtPrime, ht y, HomogeneousLocalization.val_mk,
                  Localization.mk_mul, one_mul]⟩
            map_add' := fun t₁ t₂ => by
              apply Subtype.ext
              funext x
              apply HomogeneousLocalization.val_injective
              have hval1 : (t₁ + t₂).1 x = t₁.1 x + t₂.1 x := rfl
              change (mulHomogAtPrime 𝒜 d fbar hfbar x.1 ((t₁ + t₂).1 x)).val =
                (mulHomogAtPrime 𝒜 d fbar hfbar x.1 (t₁.1 x) +
                  mulHomogAtPrime 𝒜 d fbar hfbar x.1 (t₂.1 x)).val
              rw [hval1, HomogeneousLocalization.val_add,
                val_mulHomogAtPrime, val_mulHomogAtPrime, val_mulHomogAtPrime]
              exact mul_add _ _ _
            map_smul' := fun c t => by
              apply Subtype.ext
              funext x
              apply HomogeneousLocalization.val_injective
              have hval1 : (c • t).1 x = c.1 x • t.1 x := rfl
              change (mulHomogAtPrime 𝒜 d fbar hfbar x.1 ((c • t).1 x)).val =
                (c.1 x * mulHomogAtPrime 𝒜 d fbar hfbar x.1 (t.1 x)).val
              rw [hval1, HomogeneousLocalization.val_mul,
                val_mulHomogAtPrime, val_mulHomogAtPrime]
              change Localization.mk fbar 1 * ((c.1 x).val * (t.1 x).1) =
                (c.1 x).val * (Localization.mk fbar 1 * (t.1 x).1)
              ring }
      naturality := fun {_ _} _ => by
        ext t
        rfl }

private lemma mulHomogSheafHom_app_injective (d : ℕ) (fbar : A) (hfbar : fbar ∈ 𝒜 d)
    (hreg : IsSMulRegular A fbar) (U : (Opens ↥(AlgebraicGeometry.Proj 𝒜))ᵒᵖ) :
    Function.Injective ((mulHomogSheafHom 𝒜 d fbar hfbar).val.app U) := by
  intro t₁ t₂ h
  apply Subtype.ext
  funext x
  apply mulHomogAtPrime_injective 𝒜 d fbar hfbar hreg x.1
  exact congrArg (fun s => s.1 x) h

/-- Lift a homogeneous prime ideal `x ∈ Proj 𝒜` containing `ker π` to a point of `Proj ℬ` along a
surjective graded ring homomorphism `π : 𝒜 →+*ᵍ ℬ`. -/
private def liftProjPoint (π : 𝒜 →+*ᵍ ℬ) (hπsurj : Function.Surjective π)
    (hπirr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map π)
    (x : ProjectiveSpectrum 𝒜) (hker : RingHom.ker π.toRingHom ≤ x.asHomogeneousIdeal.toIdeal) :
    { y : ProjectiveSpectrum ℬ // ProjectiveSpectrum.comap π hπirr y = x } := by
  have hcomap : (x.asHomogeneousIdeal.toIdeal.map π.toRingHom).comap π.toRingHom =
      x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.comap_map_of_surjective π.toRingHom hπsurj, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hker]
  have hprime : (x.asHomogeneousIdeal.map π).toIdeal.IsPrime := by
    change (x.asHomogeneousIdeal.toIdeal.map π.toRingHom).IsPrime
    exact Ideal.map_isPrime_of_surjective hπsurj hker
  have hrel : ¬ HomogeneousIdeal.irrelevant ℬ ≤ x.asHomogeneousIdeal.map π := by
    intro hle
    refine x.not_irrelevant_le ?_
    intro a ha
    have hmem : π a ∈ x.asHomogeneousIdeal.map π := by
      have ha0 : (DirectSum.decompose 𝒜 a 0).1 = 0 := by
        simpa [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] using ha
      have hpa : π a ∈ HomogeneousIdeal.irrelevant ℬ := by
        rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply, ← π.map_directSumDecompose,
          ha0, map_zero]
      exact hle hpa
    have : a ∈ (x.asHomogeneousIdeal.toIdeal.map π.toRingHom).comap π.toRingHom := hmem
    rwa [hcomap] at this
  refine ⟨⟨x.asHomogeneousIdeal.map π, hprime, hrel⟩, ?_⟩
  ext a
  change a ∈ (x.asHomogeneousIdeal.toIdeal.map π.toRingHom).comap π.toRingHom ↔ _
  rw [hcomap]

/-- If `π : 𝒜 →+*ᵍ ℬ` is surjective with kernel generated by a homogeneous non-zerodivisor
`fbar ∈ 𝒜 d`, then `mulHomogSheafHom` identifies `𝒪_{Proj 𝒜}(-d)` with the ideal sheaf of
`Proj.map π`. -/
noncomputable def twistingIsoIdealSheaf (d : ℕ)
    (π : 𝒜 →+*ᵍ ℬ) (hπsurj : Function.Surjective π)
    (hπirr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map π)
    (fbar : A) (hfbar : fbar ∈ 𝒜 d) (hreg : IsSMulRegular A fbar)
    (hker : RingHom.ker π.toRingHom = Ideal.span {fbar}) :
    negTwistingSheaf 𝒜 d ≅ idealSheaf (AlgebraicGeometry.Proj.map π hπirr) := by
  let i := AlgebraicGeometry.Proj.map π hπirr
  have hπf : π fbar = 0 := by
    have : fbar ∈ RingHom.ker π.toRingHom := by
      rw [hker]
      exact Ideal.subset_span rfl
    exact this
  have hcomp_zero : mulHomogSheafHom 𝒜 d fbar hfbar ≫ structureMap i = 0 := by
    apply SheafOfModules.hom_ext
    ext U t
    apply Subtype.ext
    funext y
    apply HomogeneousLocalization.val_injective
    have h1 : (((mulHomogSheafHom 𝒜 d fbar hfbar ≫ structureMap i).val.app U) t).1 y =
        HomogeneousLocalization.localRingHom π _ y.1.asHomogeneousIdeal.toIdeal rfl
          (mulHomogAtPrime 𝒜 d fbar hfbar (ProjectiveSpectrum.comap π hπirr y.1)
            (t.1 ⟨ProjectiveSpectrum.comap π hπirr y.1, y.2⟩)) := by
      have hst : (structureMap i).val.app U ((mulHomogSheafHom 𝒜 d fbar hfbar).val.app U t) =
          (i.app U.unop).hom ((mulHomogSheafHom 𝒜 d fbar hfbar).val.app U t) :=
        structureMap_app_apply i U ((mulHomogSheafHom 𝒜 d fbar hfbar).val.app U t)
      exact congrArg (fun g => g.1 y) hst
    rw [h1]
    erw [HomogeneousLocalization.val_localRingHom]
    erw [val_mulHomogAtPrime 𝒜 d fbar hfbar]
    erw [map_mul]
    erw [Localization.localRingHom_mk]
    change Localization.mk (π fbar) _ * _ =
      (0 : HomogeneousLocalization.AtPrime ℬ y.1.asHomogeneousIdeal.toIdeal).val
    rw [HomogeneousLocalization.val_zero, hπf, Localization.mk_zero, zero_mul]
  have hsurj : ∀ (U : (Opens ↥(AlgebraicGeometry.Proj 𝒜))ᵒᵖ)
      (s : (SheafOfModules.unit (AlgebraicGeometry.Proj 𝒜).ringCatSheaf).val.obj U),
      (structureMap i).val.app U s = 0 →
      ∃ t : (negTwistingSheaf 𝒜 d).val.obj U,
        (mulHomogSheafHom 𝒜 d fbar hfbar).val.app U t = s := by
    intro U s hs0
    have hs0' : ∀ (y : ProjectiveSpectrum ℬ) (hy : ProjectiveSpectrum.comap π hπirr y ∈ U.unop),
        HomogeneousLocalization.localRingHom π _ y.asHomogeneousIdeal.toIdeal rfl
          (s.1 ⟨ProjectiveSpectrum.comap π hπirr y, hy⟩) = 0 := by
      intro y hy
      have hst : (i.app U.unop).hom s = 0 := (structureMap_app_apply i U s).symm.trans hs0
      exact congrArg (fun g => g.1 ⟨y, hy⟩) hst
    have hlocal : ∀ x : U.unop, ∃ (W : Opens (ProjectiveSpectrum.top 𝒜)) (hxW : x.1 ∈ W)
        (iW : W ⟶ U.unop) (k : ℕ) (r : 𝒜 k) (w : 𝒜 (k + d))
        (hw : ∀ z : W, w.1 ∈ z.1.asHomogeneousIdeal.toIdeal.primeCompl),
        ∀ z : W, Localization.mk fbar 1 * Localization.mk r.1 ⟨w.1, hw z⟩ =
          (s.1 ⟨z.1, iW.le z.2⟩).val := by
      intro x
      rcases s.2 x with ⟨V, hxV, iV, j, a, b, hb, hfab⟩
      by_cases hfx : fbar ∈ x.1.asHomogeneousIdeal
      · have hker_le : RingHom.ker π.toRingHom ≤ x.1.asHomogeneousIdeal.toIdeal := by
          rw [hker, Ideal.span_singleton_le_iff_mem]
          exact hfx
        obtain ⟨y, hyx⟩ := liftProjPoint 𝒜 ℬ π hπsurj hπirr x.1 hker_le
        have hsy : HomogeneousLocalization.localRingHom π _ y.asHomogeneousIdeal.toIdeal rfl
            (s.1 ⟨ProjectiveSpectrum.comap π hπirr y, hyx.symm ▸ x.2⟩) = 0 :=
          hs0' y (hyx.symm ▸ x.2)
        have hfx_eq : s.1 ⟨ProjectiveSpectrum.comap π hπirr y, hyx.symm ▸ x.2⟩ =
            HomogeneousLocalization.mk ⟨j, a, b, hb ⟨ProjectiveSpectrum.comap π hπirr y, hyx.symm ▸ hxV⟩⟩ := by
          have h1 := hfab ⟨ProjectiveSpectrum.comap π hπirr y, hyx.symm ▸ hxV⟩
          dsimp only at h1
          exact h1
        have hsy_val : Localization.mk (π a.1)
            ⟨π b.1, hb ⟨ProjectiveSpectrum.comap π hπirr y, hyx.symm ▸ hxV⟩⟩ =
            (0 : Localization.AtPrime y.asHomogeneousIdeal.toIdeal) := by
          have h0 := congrArg HomogeneousLocalization.val hsy
          rw [hfx_eq] at h0
          erw [HomogeneousLocalization.val_localRingHom] at h0
          erw [HomogeneousLocalization.val_mk] at h0
          erw [Localization.localRingHom_mk] at h0
          exact h0.trans HomogeneousLocalization.val_zero
        rw [← Localization.mk_zero 1, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists] at hsy_val
        rcases hsy_val with ⟨⟨c', hc'⟩, hc'eq⟩
        dsimp only at hc'eq
        simp only [mul_zero, Submonoid.coe_one, one_mul] at hc'eq
        obtain ⟨c, rfl⟩ := hπsurj c'
        have hc_not : c ∉ x.1.asHomogeneousIdeal := by
          intro hmem
          apply hc'
          have : c ∈ (ProjectiveSpectrum.comap π hπirr y).asHomogeneousIdeal := by
            rwa [hyx]
          exact this
        have hca_ker : c * a.1 ∈ RingHom.ker π.toRingHom := by
          change π (c * a.1) = 0
          rw [map_mul]
          exact hc'eq
        let x0 : ProjectiveSpectrum 𝒜 := x.1
        have hm_ex : ∃ m : ℕ, (DirectSum.decompose 𝒜 c m).1 ∉ x0.asHomogeneousIdeal := by
          by_contra h
          push Not at h
          apply hc_not
          change c ∈ x0.asHomogeneousIdeal.toIdeal
          rw [x0.asHomogeneousIdeal.isHomogeneous.mem_iff]
          intro m
          simpa [GradedRing.proj_apply] using h m
        rcases hm_ex with ⟨m, hm⟩
        have hker_hom : (RingHom.ker π.toRingHom).IsHomogeneous 𝒜 := by
          rw [hker]
          refine Ideal.homogeneous_span 𝒜 {fbar} ?_
          rintro _ rfl
          exact ⟨d, hfbar⟩
        have hcma_ker : (DirectSum.decompose 𝒜 c m).1 * a.1 ∈ Ideal.span {fbar} := by
          rw [← hker]
          have hcomp := hker_hom (m + j) hca_ker
          rw [DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 a.2] at hcomp
          exact hcomp
        obtain ⟨e, he, u, hu⟩ := exists_homog_pos_notMem 𝒜 x0
        let cgood : A := u.1 ^ d * (DirectSum.decompose 𝒜 c m).1
        have hcgood_mem : cgood ∈ 𝒜 (d * e + m) := by
          have hup : u.1 ^ d ∈ 𝒜 (d * e) := by
            simpa [smul_eq_mul] using SetLike.pow_mem_graded d u.2
          exact SetLike.mul_mem_graded hup (DirectSum.decompose 𝒜 c m).2
        have hcgood_not : cgood ∉ x0.asHomogeneousIdeal :=
          x0.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
            (x0.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hu d) hm
        have hcgood_a : cgood * a.1 ∈ Ideal.span {fbar} := by
          change u.1 ^ d * (DirectSum.decompose 𝒜 c m).1 * a.1 ∈ Ideal.span {fbar}
          rw [mul_assoc]
          exact Ideal.mul_mem_left _ _ hcma_ker
        rw [Ideal.mem_span_singleton] at hcgood_a
        rcases hcgood_a with ⟨q, hq⟩
        let k : ℕ := (e - 1) * d + m + j
        have hkd : k + d = d * e + m + j := by
          have : (e - 1) * d + d = d * e := by
            calc
              (e - 1) * d + d = (e - 1 + 1) * d := by ring
              _ = e * d := by rw [Nat.sub_add_cancel he]
              _ = d * e := Nat.mul_comm e d
          omega
        have hcgood_a_mem : cgood * a.1 ∈ 𝒜 (k + d) := by
          rw [hkd]
          exact SetLike.mul_mem_graded hcgood_mem a.2
        have hq_eq : cgood * a.1 = fbar * (DirectSum.decompose 𝒜 q k).1 := by
          have h1 := congrArg (fun p => (DirectSum.decompose 𝒜 p (k + d)).1) hq
          rw [DirectSum.decompose_of_mem_same 𝒜 hcgood_a_mem, mul_comm fbar q,
            DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 hfbar] at h1
          rw [mul_comm fbar]
          exact h1
        have hcb_mem : cgood * b.1 ∈ 𝒜 (k + d) := by
          rw [hkd]
          exact SetLike.mul_mem_graded hcgood_mem b.2
        refine ⟨V ⊓ ProjectiveSpectrum.basicOpen 𝒜 cgood, ⟨hxV, hcgood_not⟩,
          Opens.infLELeft _ _ ≫ iV, k, DirectSum.decompose 𝒜 q k, ⟨cgood * b.1, hcb_mem⟩,
          fun z => z.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem z.2.2 (hb ⟨z.1, z.2.1⟩),
          fun z => ?_⟩
        rw [Localization.mk_mul, one_mul, ← hq_eq]
        have hfz := hfab ⟨z.1, z.2.1⟩
        dsimp only at hfz
        change _ = (s.1 (iV ⟨z.1, z.2.1⟩)).val
        rw [hfz, HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp [mul_left_comm, mul_comm]
      · have hbf : b.1 * fbar ∈ 𝒜 (j + d) := SetLike.mul_mem_graded b.2 hfbar
        refine ⟨V ⊓ ProjectiveSpectrum.basicOpen 𝒜 fbar, ⟨hxV, hfx⟩,
          Opens.infLELeft _ _ ≫ iV, j, a, ⟨b.1 * fbar, hbf⟩,
          fun z => z.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem (hb ⟨z.1, z.2.1⟩) z.2.2,
          fun z => ?_⟩
        rw [Localization.mk_mul, one_mul]
        have hfz := hfab ⟨z.1, z.2.1⟩
        dsimp only at hfz
        change _ = (s.1 (iV ⟨z.1, z.2.1⟩)).val
        rw [hfz, HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp [mul_left_comm, mul_comm]
    let t_fun : ∀ x : U.unop, twistAtPrime 𝒜 d x.1 := fun x =>
      let W := Classical.choose (hlocal x)
      let hxW := Classical.choose (Classical.choose_spec (hlocal x))
      let h1 := Classical.choose_spec (Classical.choose_spec (hlocal x))
      let h2 := Classical.choose_spec h1
      let k := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let r : 𝒜 k := Classical.choose h3
      let h4 := Classical.choose_spec h3
      let w : 𝒜 (k + d) := Classical.choose h4
      let h5 := Classical.choose_spec h4
      let hw := Classical.choose h5
      ⟨Localization.mk r.1 ⟨w.1, hw ⟨x.1, hxW⟩⟩, ⟨k, r, w, hw ⟨x.1, hxW⟩, rfl⟩⟩
    have ht_mul : ∀ x : U.unop, mulHomogAtPrime 𝒜 d fbar hfbar x.1 (t_fun x) = s.1 x := by
      intro x
      apply HomogeneousLocalization.val_injective
      erw [val_mulHomogAtPrime 𝒜 d fbar hfbar]
      have hspec := Classical.choose_spec
        (Classical.choose_spec
          (Classical.choose_spec
            (Classical.choose_spec
              (Classical.choose_spec
                (Classical.choose_spec (Classical.choose_spec (hlocal x)))))))
      exact hspec ⟨x.1, Classical.choose (Classical.choose_spec (hlocal x))⟩
    have ht_loc : (isLocallyTwistFraction 𝒜 d).pred t_fun := by
      intro x
      rcases hlocal x with ⟨W, hxW, iW, k, r, w, hw, hloc⟩
      refine ⟨W, hxW, iW, k, r, w, hw, fun z => ?_⟩
      let tz : twistAtPrime 𝒜 d z.1 := ⟨Localization.mk r.1 ⟨w.1, hw z⟩, ⟨k, r, w, hw z, rfl⟩⟩
      have heq : t_fun ⟨z.1, iW.le z.2⟩ = tz := by
        apply mulHomogAtPrime_injective 𝒜 d fbar hfbar hreg z.1
        rw [ht_mul ⟨z.1, iW.le z.2⟩]
        apply HomogeneousLocalization.val_injective
        rw [val_mulHomogAtPrime]
        exact (hloc z).symm
      exact congrArg Subtype.val heq
    refine ⟨⟨t_fun, ht_loc⟩, ?_⟩
    apply Subtype.ext
    funext x
    exact ht_mul x
  have hlimit : IsLimit (KernelFork.ofι (mulHomogSheafHom 𝒜 d fbar hfbar) hcomp_zero) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun {M} φ hφ =>
        { val :=
            { app := fun U =>
                ModuleCat.ofHom
                  (X := M.val.obj U)
                  (Y := (negTwistingSheaf 𝒜 d).val.obj U)
                  { toFun := fun m =>
                      Classical.choose (hsurj U (φ.val.app U m)
                        (congrArg (fun (f : M ⟶ _) => f.val.app U m) hφ))
                    map_add' := fun m₁ m₂ => by
                      apply mulHomogSheafHom_app_injective 𝒜 d fbar hfbar hreg U
                      have h1 := Classical.choose_spec (hsurj U (φ.val.app U (m₁ + m₂))
                        (congrArg (fun (f : M ⟶ _) => f.val.app U (m₁ + m₂)) hφ))
                      have h2 := Classical.choose_spec (hsurj U (φ.val.app U m₁)
                        (congrArg (fun (f : M ⟶ _) => f.val.app U m₁) hφ))
                      have h3 := Classical.choose_spec (hsurj U (φ.val.app U m₂)
                        (congrArg (fun (f : M ⟶ _) => f.val.app U m₂) hφ))
                      exact h1.trans ((map_add (φ.val.app U).hom m₁ m₂).trans
                        ((congrArg₂ HAdd.hAdd h2.symm h3.symm).trans
                          (map_add ((mulHomogSheafHom 𝒜 d fbar hfbar).val.app U).hom _ _).symm))
                    map_smul' := fun r m => by
                      apply mulHomogSheafHom_app_injective 𝒜 d fbar hfbar hreg U
                      have h1 := Classical.choose_spec (hsurj U (φ.val.app U (r • m))
                        (congrArg (fun (f : M ⟶ _) => f.val.app U (r • m)) hφ))
                      have h2 := Classical.choose_spec (hsurj U (φ.val.app U m)
                        (congrArg (fun (f : M ⟶ _) => f.val.app U m) hφ))
                      exact h1.trans ((map_smul (φ.val.app U).hom r m).trans
                        ((congrArg (r • ·) h2.symm).trans
                          (map_smul ((mulHomogSheafHom 𝒜 d fbar hfbar).val.app U).hom r _).symm)) }
              naturality := fun {U V} g => by
                ext m
                apply mulHomogSheafHom_app_injective 𝒜 d fbar hfbar hreg V
                have hnatφ : φ.val.app V (M.val.map g m) =
                    (SheafOfModules.unit (AlgebraicGeometry.Proj 𝒜).ringCatSheaf).val.map g
                      (φ.val.app U m) :=
                  congrArg (fun f => f m) (congrArg ModuleCat.Hom.hom (φ.val.naturality g))
                have h1 := Classical.choose_spec (hsurj U (φ.val.app U m)
                  (congrArg (fun (f : M ⟶ _) => f.val.app U m) hφ))
                have h2 := Classical.choose_spec (hsurj V (φ.val.app V (M.val.map g m))
                  (congrArg (fun (f : M ⟶ _) => f.val.app V (M.val.map g m)) hφ))
                have hnatμ : (mulHomogSheafHom 𝒜 d fbar hfbar).val.app V
                    ((negTwistingSheaf 𝒜 d).val.map g
                      (Classical.choose (hsurj U (φ.val.app U m)
                        (congrArg (fun (f : M ⟶ _) => f.val.app U m) hφ)))) =
                    (SheafOfModules.unit (AlgebraicGeometry.Proj 𝒜).ringCatSheaf).val.map g
                      ((mulHomogSheafHom 𝒜 d fbar hfbar).val.app U
                        (Classical.choose (hsurj U (φ.val.app U m)
                          (congrArg (fun (f : M ⟶ _) => f.val.app U m) hφ)))) :=
                  congrArg
                    (fun f => f (Classical.choose (hsurj U (φ.val.app U m)
                      (congrArg (fun (f : M ⟶ _) => f.val.app U m) hφ))))
                    (congrArg ModuleCat.Hom.hom ((mulHomogSheafHom 𝒜 d fbar hfbar).val.naturality g))
                exact h2.trans (hnatφ.trans ((congrArg _ h1.symm).trans hnatμ.symm)) } })
      (fun {M} φ hφ => by
        apply SheafOfModules.hom_ext
        ext U m
        exact Classical.choose_spec (hsurj U (φ.val.app U m)
          (congrArg (fun (f : M ⟶ _) => f.val.app U m) hφ)))
      (fun {M} φ hφ ψ hψ => by
        apply SheafOfModules.hom_ext
        ext U m
        apply mulHomogSheafHom_app_injective 𝒜 d fbar hfbar hreg U
        have h1 : (mulHomogSheafHom 𝒜 d fbar hfbar).val.app U (ψ.val.app U m) = φ.val.app U m :=
          congrArg (fun (f : M ⟶ _) => f.val.app U m) hψ
        have h2 := Classical.choose_spec (hsurj U (φ.val.app U m)
          (congrArg (fun (f : M ⟶ _) => f.val.app U m) hφ))
        exact h1.trans h2.symm)
  exact Limits.IsLimit.conePointUniqueUpToIso hlimit (Limits.limit.isLimit _)

/-- Canonical morphism `𝒪_{Proj 𝒜}(-d) ⟶ i_* 𝒪_{Proj ℬ}(-d)` induced by `π : 𝒜 →+*ᵍ ℬ`. -/
private noncomputable def twistingPushforwardMap (d : ℕ)
    (π : 𝒜 →+*ᵍ ℬ) (hπirr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map π) :
    negTwistingSheaf 𝒜 d ⟶
      (Scheme.Modules.pushforward (AlgebraicGeometry.Proj.map π hπirr)).obj
        (negTwistingSheaf ℬ d) where
  val :=
    { app := fun U =>
        letI : AddCommGroup ((negTwistingSheafInType 𝒜 d).obj.obj U) :=
          negTwistingAddCommGroup 𝒜 d U
        letI : Module ((AlgebraicGeometry.Proj 𝒜).ringCatSheaf.obj.obj U)
            ((negTwistingSheafInType 𝒜 d).obj.obj U) :=
          negTwistingModule 𝒜 d U
        letI : AddCommGroup ((negTwistingSheafInType ℬ d).obj.obj
            (.op (AlgebraicGeometry.Proj.map π hπirr ⁻¹ᵁ U.unop))) :=
          negTwistingAddCommGroup ℬ d (.op (AlgebraicGeometry.Proj.map π hπirr ⁻¹ᵁ U.unop))
        letI : Module ((AlgebraicGeometry.Proj ℬ).ringCatSheaf.obj.obj
            (.op (AlgebraicGeometry.Proj.map π hπirr ⁻¹ᵁ U.unop)))
            ((negTwistingSheafInType ℬ d).obj.obj
              (.op (AlgebraicGeometry.Proj.map π hπirr ⁻¹ᵁ U.unop))) :=
          negTwistingModule ℬ d (.op (AlgebraicGeometry.Proj.map π hπirr ⁻¹ᵁ U.unop))
        ModuleCat.ofHom
          (X := (negTwistingPresheaf 𝒜 d).obj U)
          (Y := ((Scheme.Modules.pushforward (AlgebraicGeometry.Proj.map π hπirr)).obj
            (negTwistingSheaf ℬ d)).val.obj U)
          { toFun := fun t =>
              ⟨fun y =>
                ⟨Localization.localRingHom
                  (ProjectiveSpectrum.comap π hπirr y.1).asHomogeneousIdeal.toIdeal
                  y.1.asHomogeneousIdeal.toIdeal π.toRingHom rfl
                  (t.1 ⟨ProjectiveSpectrum.comap π hπirr y.1, y.2⟩).1, by
                  rcases (t.1 ⟨ProjectiveSpectrum.comap π hπirr y.1, y.2⟩).2 with
                    ⟨j, r, s, hs, hval⟩
                  refine ⟨j, ⟨π r.1, π.map_mem r.2⟩, ⟨π s.1, π.map_mem s.2⟩, hs, ?_⟩
                  rw [hval]
                  erw [Localization.localRingHom_mk]
                  rfl⟩, by
                intro y
                rcases t.2 ⟨ProjectiveSpectrum.comap π hπirr y.1, y.2⟩ with
                  ⟨V, hyV, iV, j, r, s, hs, ht⟩
                refine ⟨AlgebraicGeometry.Proj.map π hπirr ⁻¹ᵁ V, hyV,
                  (Opens.map (AlgebraicGeometry.Proj.map π hπirr).base).map iV,
                  j, ⟨π r.1, π.map_mem r.2⟩, ⟨π s.1, π.map_mem s.2⟩,
                  fun z => hs ⟨ProjectiveSpectrum.comap π hπirr z.1, z.2⟩, fun z => ?_⟩
                change Localization.localRingHom _ _ π.toRingHom rfl
                  (t.1 (iV ⟨ProjectiveSpectrum.comap π hπirr z.1, z.2⟩)).1 = _
                rw [ht ⟨ProjectiveSpectrum.comap π hπirr z.1, z.2⟩]
                erw [Localization.localRingHom_mk]
                rfl⟩
            map_add' := fun t₁ t₂ => by
              apply Subtype.ext
              funext y
              apply Subtype.ext
              exact map_add _ _ _
            map_smul' := fun c t => by
              apply Subtype.ext
              funext y
              apply Subtype.ext
              change Localization.localRingHom _ _ π.toRingHom rfl
                ((c.1 ⟨ProjectiveSpectrum.comap π hπirr y.1, y.2⟩).val *
                  (t.1 ⟨ProjectiveSpectrum.comap π hπirr y.1, y.2⟩).1) =
                (HomogeneousLocalization.localRingHom π _ y.1.asHomogeneousIdeal.toIdeal rfl
                  (c.1 ⟨ProjectiveSpectrum.comap π hπirr y.1, y.2⟩)).val *
                  Localization.localRingHom _ _ π.toRingHom rfl
                    (t.1 ⟨ProjectiveSpectrum.comap π hπirr y.1, y.2⟩).1
              erw [map_mul, HomogeneousLocalization.val_localRingHom]
              rfl }
      naturality := fun {_ _} _ => by
        ext t
        rfl }

/-- Standard basis section `1 / h^d` of `𝒪_{Proj 𝒜}(-d)` on `D_+(h)` for `h ∈ 𝒜 1`. -/
private noncomputable def basisTwistSection (d : ℕ) (h : A) (hh : h ∈ 𝒜 1) :
    Γ(negTwistingSheaf 𝒜 d, (ProjectiveSpectrum.basicOpen 𝒜 h : Opens ↥(AlgebraicGeometry.Proj 𝒜))) :=
  have hpow : h ^ d ∈ 𝒜 (0 + d) := by
    simpa [smul_eq_mul, zero_add, mul_one] using SetLike.pow_mem_graded d hh
  ⟨fun x =>
    ⟨Localization.mk 1 ⟨h ^ d, x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem x.2 d⟩,
      ⟨0, ⟨1, SetLike.GradedOne.one_mem⟩, ⟨h ^ d, hpow⟩,
        x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem x.2 d, rfl⟩⟩,
    fun x => ⟨ProjectiveSpectrum.basicOpen 𝒜 h, x.2, 𝟙 _, 0,
      ⟨1, SetLike.GradedOne.one_mem⟩, ⟨h ^ d, hpow⟩,
      fun y => y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem y.2 d, fun _ => rfl⟩⟩

/-- Multiplication by `h^d` turns a section of `𝒪_{Proj 𝒜}(-d)` on `W` into a section of
`𝒪_{Proj 𝒜}` on `W`. -/
private noncomputable def coeffOfTwist (d : ℕ) (h : A) (hh : h ∈ 𝒜 1)
    {W : Opens ↥(AlgebraicGeometry.Proj 𝒜)}
    (t : Γ(negTwistingSheaf 𝒜 d, W)) :
    Γ(AlgebraicGeometry.Proj 𝒜, W) :=
  have hpow : h ^ d ∈ 𝒜 d := by
    simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded d hh
  (mulHomogSheafHom 𝒜 d (h ^ d) hpow).val.app (.op W) t

private lemma smul_basisTwistSection_eq (d : ℕ) (h : A) (hh : h ∈ 𝒜 1)
    {W : Opens ↥(AlgebraicGeometry.Proj 𝒜)}
    (hW : W ⟶ (ProjectiveSpectrum.basicOpen 𝒜 h : Opens ↥(AlgebraicGeometry.Proj 𝒜)))
    (t : Γ(negTwistingSheaf 𝒜 d, W)) :
    coeffOfTwist 𝒜 d h hh t •
      ((negTwistingSheaf 𝒜 d).presheaf.map hW.op (basisTwistSection 𝒜 d h hh)) = t := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  have hpow : h ^ d ∈ 𝒜 d := by
    simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded d hh
  change (mulHomogAtPrime 𝒜 d (h ^ d) hpow x.1 (t.1 x)).val *
      Localization.mk 1 ⟨h ^ d, x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hW.le x.2) d⟩ =
    (t.1 x).1
  rw [val_mulHomogAtPrime, mul_right_comm, Localization.mk_mul, one_mul, mul_one]
  have hself : Localization.mk (h ^ d)
      ⟨h ^ d, x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hW.le x.2) d⟩ = 1 :=
    Localization.mk_self ⟨h ^ d, x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hW.le x.2) d⟩
  rw [hself, one_mul]

/-- Transition function `(h₂ / h₁)^d` on `D_+(h₁) ⊓ D_+(h₂)`. -/
private noncomputable def transSection (d : ℕ) (h₁ h₂ : A) (hh₁ : h₁ ∈ 𝒜 1) (hh₂ : h₂ ∈ 𝒜 1) :
    Γ(AlgebraicGeometry.Proj 𝒜,
      (ProjectiveSpectrum.basicOpen 𝒜 h₁ : Opens ↥(AlgebraicGeometry.Proj 𝒜)) ⊓
      (ProjectiveSpectrum.basicOpen 𝒜 h₂ : Opens ↥(AlgebraicGeometry.Proj 𝒜))) :=
  have hp1 : h₁ ^ d ∈ 𝒜 d := by
    simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded d hh₁
  have hp2 : h₂ ^ d ∈ 𝒜 d := by
    simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded d hh₂
  ⟨fun x => HomogeneousLocalization.mk ⟨d, ⟨h₂ ^ d, hp2⟩, ⟨h₁ ^ d, hp1⟩,
      x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem x.2.1 d⟩,
    fun x => ⟨ProjectiveSpectrum.basicOpen 𝒜 h₁ ⊓ ProjectiveSpectrum.basicOpen 𝒜 h₂, x.2, 𝟙 _,
      d, ⟨h₂ ^ d, hp2⟩, ⟨h₁ ^ d, hp1⟩,
      fun y => y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem y.2.1 d, fun _ => rfl⟩⟩

private lemma basisTwistSection_transition (d : ℕ) (h₁ h₂ : A) (hh₁ : h₁ ∈ 𝒜 1) (hh₂ : h₂ ∈ 𝒜 1) :
    (negTwistingSheaf 𝒜 d).presheaf.map
        (Opens.infLELeft (ProjectiveSpectrum.basicOpen 𝒜 h₁ : Opens ↥(AlgebraicGeometry.Proj 𝒜))
          (ProjectiveSpectrum.basicOpen 𝒜 h₂)).op
        (basisTwistSection 𝒜 d h₁ hh₁) =
      transSection 𝒜 d h₁ h₂ hh₁ hh₂ •
        (negTwistingSheaf 𝒜 d).presheaf.map
          (Opens.infLERight (ProjectiveSpectrum.basicOpen 𝒜 h₁ : Opens ↥(AlgebraicGeometry.Proj 𝒜))
            (ProjectiveSpectrum.basicOpen 𝒜 h₂)).op
          (basisTwistSection 𝒜 d h₂ hh₂) := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  change Localization.mk 1 ⟨h₁ ^ d, _⟩ =
    (HomogeneousLocalization.mk ⟨d, _, _, _⟩).val * Localization.mk 1 ⟨h₂ ^ d, _⟩
  rw [HomogeneousLocalization.val_mk, Localization.mk_mul, mul_one,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp [mul_comm]

/-- Pullback of `𝒪_{Proj 𝒜}(-d)` along `Proj.map π` is isomorphic to `𝒪_{Proj ℬ}(-d)` whenever
`Proj ℬ` is covered by `D_+(π (xs j))` for a family of degree-1 elements `xs j ∈ 𝒜 1`. -/
noncomputable def pullbackTwistingIso {ι : Type*} (d : ℕ)
    (π : 𝒜 →+*ᵍ ℬ) (hπirr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map π)
    (xs : ι → A) (hxs : ∀ j, xs j ∈ 𝒜 1)
    (hcover : ⨆ j, ProjectiveSpectrum.basicOpen ℬ (π (xs j)) = ⊤) :
    (Scheme.Modules.pullback (AlgebraicGeometry.Proj.map π hπirr)).obj (negTwistingSheaf 𝒜 d) ≅
      negTwistingSheaf ℬ d := by
  let i := AlgebraicGeometry.Proj.map π hπirr
  let F : (AlgebraicGeometry.Proj 𝒜).Modules := negTwistingSheaf 𝒜 d
  let F' : (AlgebraicGeometry.Proj ℬ).Modules := negTwistingSheaf ℬ d
  let α : F ⟶ (Scheme.Modules.pushforward i).obj F' := twistingPushforwardMap 𝒜 ℬ d π hπirr
  let U : ι → Opens ↥(AlgebraicGeometry.Proj 𝒜) := fun j => ProjectiveSpectrum.basicOpen 𝒜 (xs j)
  let V : ι → Opens ↥(AlgebraicGeometry.Proj ℬ) := fun j => ProjectiveSpectrum.basicOpen ℬ (π (xs j))
  have hxsB : ∀ j, π (xs j) ∈ ℬ 1 := fun j => π.map_mem (hxs j)
  have hα_basis : ∀ j, α.app (U j) (basisTwistSection 𝒜 d (xs j) (hxs j)) =
      basisTwistSection ℬ d (π (xs j)) (hxsB j) := by
    intro j
    apply Subtype.ext
    funext y
    apply Subtype.ext
    change Localization.localRingHom _ _ π.toRingHom rfl (Localization.mk 1 ⟨(xs j) ^ d, _⟩) = _
    erw [Localization.localRingHom_mk]
    simp only [GradedRingHom.coe_toRingHom, map_one, map_pow]
    rfl
  have hcoeff_trans : ∀ (j l : ι) (W : Opens ↥(AlgebraicGeometry.Proj ℬ))
      (hWj : W ⟶ V j) (hWl : W ⟶ V l)
      (t : Γ(F', W)),
      coeffOfTwist ℬ d (π (xs j)) (hxsB j) t *
        ((AlgebraicGeometry.Proj ℬ).presheaf.map
          (homOfLE (le_inf hWj.le hWl.le) : W ⟶ V j ⊓ V l).op
          ((i.app (U j ⊓ U l)).hom (transSection 𝒜 d (xs j) (xs l) (hxs j) (hxs l)))) =
        coeffOfTwist ℬ d (π (xs l)) (hxsB l) t := by
    intro j l W hWj hWl t
    apply Subtype.ext
    funext y
    apply HomogeneousLocalization.val_injective
    have hpj : (π (xs j)) ^ d ∈ ℬ d := by
      simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded d (hxsB j)
    have hpl : (π (xs l)) ^ d ∈ ℬ d := by
      simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded d (hxsB l)
    change (mulHomogAtPrime ℬ d ((π (xs j)) ^ d) hpj y.1 (t.1 y) *
        HomogeneousLocalization.localRingHom π _ y.1.asHomogeneousIdeal.toIdeal rfl
          (HomogeneousLocalization.mk ⟨d, _, _, _⟩)).val =
      (mulHomogAtPrime ℬ d ((π (xs l)) ^ d) hpl y.1 (t.1 y)).val
    rw [HomogeneousLocalization.val_mul, val_mulHomogAtPrime, val_mulHomogAtPrime]
    erw [HomogeneousLocalization.val_localRingHom]
    erw [HomogeneousLocalization.val_mk]
    erw [Localization.localRingHom_mk]
    simp only [map_pow]
    have hmul : Localization.mk ((π (xs j)) ^ d) 1 *
        Localization.mk ((π (xs l)) ^ d)
          ⟨(π (xs j)) ^ d, y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hWj.le y.2) d⟩ =
        Localization.mk ((π (xs l)) ^ d) 1 := by
      rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp
    calc
      Localization.mk ((π (xs j)) ^ d) 1 * (t.1 y).1 *
          Localization.mk ((π (xs l)) ^ d)
            ⟨(π (xs j)) ^ d, y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hWj.le y.2) d⟩
        = (Localization.mk ((π (xs j)) ^ d) 1 *
            Localization.mk ((π (xs l)) ^ d)
              ⟨(π (xs j)) ^ d, y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hWj.le y.2) d⟩) *
            (t.1 y).1 := by ring
      _ = Localization.mk ((π (xs l)) ^ d) 1 * (t.1 y).1 := by rw [hmul]
  have hcovW : ∀ W : Opens ↥(AlgebraicGeometry.Proj ℬ), W ≤ ⨆ j, (W ⊓ V j) := by
    intro W y hy
    have hy' : y ∈ (⨆ j, V j : Opens ↥(AlgebraicGeometry.Proj ℬ)) := by
      change y ∈ ⨆ j, ProjectiveSpectrum.basicOpen ℬ (π (xs j))
      rw [hcover]
      trivial
    rw [Opens.mem_iSup] at hy' ⊢
    rcases hy' with ⟨j, hj⟩
    exact ⟨j, ⟨hy, hj⟩⟩
  have hbij : ∀ G : (AlgebraicGeometry.Proj ℬ).Modules,
      Function.Bijective (fun φ : F' ⟶ G => α ≫ (Scheme.Modules.pushforward i).map φ) := by
    intro G
    let Gsh : TopCat.Sheaf AddCommGrpCat (AlgebraicGeometry.Proj ℬ) := ⟨G.presheaf, G.isSheaf⟩
    constructor
    · intro φ₁ φ₂ hφ
      apply Scheme.Modules.hom_ext
      intro W
      ext t
      refine TopCat.Sheaf.eq_of_locally_eq' Gsh (fun j => W ⊓ V j) W
        (fun j => Opens.infLELeft W (V j)) (hcovW W) _ _ fun j => ?_
      change G.presheaf.map (Opens.infLELeft W (V j)).op (φ₁.app W t) =
        G.presheaf.map (Opens.infLELeft W (V j)).op (φ₂.app W t)
      rw [← sheafHom_naturality_apply φ₁ (Opens.infLELeft W (V j)) t,
        ← sheafHom_naturality_apply φ₂ (Opens.infLELeft W (V j)) t]
      let tj := F'.presheaf.map (Opens.infLELeft W (V j)).op t
      have hdecomp : coeffOfTwist ℬ d (π (xs j)) (hxsB j) tj •
          (F'.presheaf.map (Opens.infLERight W (V j)).op
            (basisTwistSection ℬ d (π (xs j)) (hxsB j))) = tj :=
        smul_basisTwistSection_eq ℬ d (π (xs j)) (hxsB j) (Opens.infLERight W (V j)) tj
      change φ₁.app (W ⊓ V j) tj = φ₂.app (W ⊓ V j) tj
      rw [← hdecomp, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
      congr 1
      rw [sheafHom_naturality_apply φ₁ (Opens.infLERight W (V j)),
        sheafHom_naturality_apply φ₂ (Opens.infLERight W (V j))]
      congr 1
      have hbasis := congrArg
        (fun (f : F ⟶ _) => f.app (U j) (basisTwistSection 𝒜 d (xs j) (hxs j))) hφ
      change φ₁.app (V j) (α.app (U j) (basisTwistSection 𝒜 d (xs j) (hxs j))) =
        φ₂.app (V j) (α.app (U j) (basisTwistSection 𝒜 d (xs j) (hxs j))) at hbasis
      rwa [hα_basis j] at hbasis
    · intro ψ
      let locSec : ∀ (W : Opens ↥(AlgebraicGeometry.Proj ℬ)) (t : Γ(F', W)) (j : ι),
          Γ(G, W ⊓ V j) := fun W t j =>
        coeffOfTwist ℬ d (π (xs j)) (hxsB j) (F'.presheaf.map (Opens.infLELeft W (V j)).op t) •
          G.presheaf.map (Opens.infLERight W (V j)).op
            (ψ.app (U j) (basisTwistSection 𝒜 d (xs j) (hxs j)))
      have hcompat : ∀ (W : Opens ↥(AlgebraicGeometry.Proj ℬ)) (t : Γ(F', W)),
          TopCat.Presheaf.IsCompatible Gsh.1 (fun j => W ⊓ V j) (locSec W t) := by
        intro W t j l
        let Wjl := (W ⊓ V j) ⊓ (W ⊓ V l)
        have hWjl_W : Wjl ≤ W := inf_le_left.trans inf_le_left
        have hWjl_Vj : Wjl ≤ V j := inf_le_left.trans inf_le_right
        have hWjl_Vl : Wjl ≤ V l := inf_le_right.trans inf_le_right
        have hWjl_Vjl : Wjl ≤ V j ⊓ V l := le_inf hWjl_Vj hWjl_Vl
        change G.presheaf.map (Opens.infLELeft (W ⊓ V j) (W ⊓ V l)).op (locSec W t j) =
          G.presheaf.map (Opens.infLERight (W ⊓ V j) (W ⊓ V l)).op (locSec W t l)
        dsimp only [locSec]
        rw [G.map_smul, G.map_smul]
        let sj : Γ(G, V j) := ψ.app (U j) (basisTwistSection 𝒜 d (xs j) (hxs j))
        let sl : Γ(G, V l) := ψ.app (U l) (basisTwistSection 𝒜 d (xs l) (hxs l))
        let tjl : Γ(AlgebraicGeometry.Proj ℬ, V j ⊓ V l) :=
          (i.app (U j ⊓ U l)).hom (transSection 𝒜 d (xs j) (xs l) (hxs j) (hxs l))
        have hcomp_l : G.presheaf.map (Opens.infLELeft (W ⊓ V j) (W ⊓ V l)).op
            (G.presheaf.map (Opens.infLERight W (V j)).op sj) =
            G.presheaf.map (homOfLE hWjl_Vj).op sj := by
          rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp]
          rfl
        have hcomp_r : G.presheaf.map (Opens.infLERight (W ⊓ V j) (W ⊓ V l)).op
            (G.presheaf.map (Opens.infLERight W (V l)).op sl) =
            G.presheaf.map (homOfLE hWjl_Vl).op sl := by
          rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp]
          rfl
        have hψ_tr : G.presheaf.map (homOfLE hWjl_Vj).op sj =
            ((AlgebraicGeometry.Proj ℬ).presheaf.map (homOfLE hWjl_Vjl).op tjl) •
              G.presheaf.map (homOfLE hWjl_Vl).op sl := by
          have h1 : ψ.app (U j ⊓ U l)
              (F.presheaf.map (Opens.infLELeft (U j) (U l)).op
                (basisTwistSection 𝒜 d (xs j) (hxs j))) =
              G.presheaf.map (Opens.infLELeft (V j) (V l)).op sj :=
            sheafHom_naturality_apply ψ (Opens.infLELeft (U j) (U l))
              (basisTwistSection 𝒜 d (xs j) (hxs j))
          have h2 : ψ.app (U j ⊓ U l)
              (F.presheaf.map (Opens.infLERight (U j) (U l)).op
                (basisTwistSection 𝒜 d (xs l) (hxs l))) =
              G.presheaf.map (Opens.infLERight (V j) (V l)).op sl :=
            sheafHom_naturality_apply ψ (Opens.infLERight (U j) (U l))
              (basisTwistSection 𝒜 d (xs l) (hxs l))
          have htr := congrArg (ψ.app (U j ⊓ U l))
            (basisTwistSection_transition 𝒜 d (xs j) (xs l) (hxs j) (hxs l))
          rw [Scheme.Modules.Hom.app_smul] at htr
          have h12 : G.presheaf.map (Opens.infLELeft (V j) (V l)).op sj =
              tjl • G.presheaf.map (Opens.infLERight (V j) (V l)).op sl := by
            rw [← h1, ← h2]
            exact htr
          have hres := congrArg (G.presheaf.map (homOfLE hWjl_Vjl).op) h12
          rw [G.map_smul] at hres
          have hl' : G.presheaf.map (homOfLE hWjl_Vjl).op
              (G.presheaf.map (Opens.infLELeft (V j) (V l)).op sj) =
              G.presheaf.map (homOfLE hWjl_Vj).op sj := by
            rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp]
            rfl
          have hr' : G.presheaf.map (homOfLE hWjl_Vjl).op
              (G.presheaf.map (Opens.infLERight (V j) (V l)).op sl) =
              G.presheaf.map (homOfLE hWjl_Vl).op sl := by
            rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp]
            rfl
          rw [hl', hr'] at hres
          exact hres
        rw [hcomp_l, hcomp_r, hψ_tr, ← mul_smul]
        congr 1
        have hcoeff_j : ((AlgebraicGeometry.Proj ℬ).presheaf.map
            (Opens.infLELeft (W ⊓ V j) (W ⊓ V l)).op)
            (coeffOfTwist ℬ d (π (xs j)) (hxsB j)
              (F'.presheaf.map (Opens.infLELeft W (V j)).op t)) =
            coeffOfTwist ℬ d (π (xs j)) (hxsB j) (F'.presheaf.map (homOfLE hWjl_W).op t) := rfl
        have hcoeff_l : ((AlgebraicGeometry.Proj ℬ).presheaf.map
            (Opens.infLERight (W ⊓ V j) (W ⊓ V l)).op)
            (coeffOfTwist ℬ d (π (xs l)) (hxsB l)
              (F'.presheaf.map (Opens.infLELeft W (V l)).op t)) =
            coeffOfTwist ℬ d (π (xs l)) (hxsB l) (F'.presheaf.map (homOfLE hWjl_W).op t) := rfl
        rw [hcoeff_j, hcoeff_l]
        exact hcoeff_trans j l Wjl (homOfLE hWjl_Vj) (homOfLE hWjl_Vl)
          (F'.presheaf.map (homOfLE hWjl_W).op t)
      let glueFun : ∀ (W : Opens ↥(AlgebraicGeometry.Proj ℬ)), Γ(F', W) → Γ(G, W) := fun W t =>
        Classical.choose (TopCat.Sheaf.existsUnique_gluing' Gsh (fun j => W ⊓ V j) W
          (fun j => Opens.infLELeft W (V j)) (hcovW W) (locSec W t) (hcompat W t))
      have hglueSpec : ∀ (W : Opens ↥(AlgebraicGeometry.Proj ℬ)) (t : Γ(F', W)) (j : ι),
          G.presheaf.map (Opens.infLELeft W (V j)).op (glueFun W t) = locSec W t j := fun W t =>
        (Classical.choose_spec (TopCat.Sheaf.existsUnique_gluing' Gsh (fun j => W ⊓ V j) W
          (fun j => Opens.infLELeft W (V j)) (hcovW W) (locSec W t) (hcompat W t))).1
      let φ : F' ⟶ G :=
        { val :=
            { app := fun W =>
                ModuleCat.ofHom
                  (X := F'.val.obj W)
                  (Y := G.val.obj W)
                  { toFun := glueFun W.unop
                    map_add' := fun t₁ t₂ => by
                      refine TopCat.Sheaf.eq_of_locally_eq' Gsh (fun j => W.unop ⊓ V j) W.unop
                        (fun j => Opens.infLELeft W.unop (V j)) (hcovW W.unop) _ _ fun j => ?_
                      let t₁' : Γ(F', W.unop) := t₁
                      let t₂' : Γ(F', W.unop) := t₂
                      change G.presheaf.map (Opens.infLELeft W.unop (V j)).op
                          (glueFun W.unop (t₁' + t₂')) =
                        G.presheaf.map (Opens.infLELeft W.unop (V j)).op
                          (glueFun W.unop t₁' + glueFun W.unop t₂')
                      erw [hglueSpec W.unop (t₁' + t₂') j, map_add, hglueSpec W.unop t₁' j,
                        hglueSpec W.unop t₂' j]
                      dsimp only [locSec, coeffOfTwist]
                      rw [map_add]
                      erw [map_add ((mulHomogSheafHom ℬ d (π (xs j) ^ d) _).val.app _).hom]
                      exact add_smul _ _ _
                    map_smul' := fun r t => by
                      refine TopCat.Sheaf.eq_of_locally_eq' Gsh (fun j => W.unop ⊓ V j) W.unop
                        (fun j => Opens.infLELeft W.unop (V j)) (hcovW W.unop) _ _ fun j => ?_
                      let r' : Γ(AlgebraicGeometry.Proj ℬ, W.unop) := r
                      let t' : Γ(F', W.unop) := t
                      change G.presheaf.map (Opens.infLELeft W.unop (V j)).op
                          (glueFun W.unop (r' • t')) =
                        G.presheaf.map (Opens.infLELeft W.unop (V j)).op
                          (r' • glueFun W.unop t')
                      erw [hglueSpec W.unop (r' • t') j, G.map_smul, hglueSpec W.unop t' j]
                      dsimp only [locSec, coeffOfTwist]
                      rw [F'.map_smul]
                      erw [Scheme.Modules.Hom.app_smul (mulHomogSheafHom ℬ d (π (xs j) ^ d) _)]
                      exact mul_smul _ _ _ }
              naturality := fun {W₁ W₂} g => by
                ext t
                refine TopCat.Sheaf.eq_of_locally_eq' Gsh (fun j => W₂.unop ⊓ V j) W₂.unop
                  (fun j => Opens.infLELeft W₂.unop (V j)) (hcovW W₂.unop) _ _ fun j => ?_
                change G.presheaf.map (Opens.infLELeft W₂.unop (V j)).op
                    (glueFun W₂.unop (F'.presheaf.map g t)) =
                  G.presheaf.map (Opens.infLELeft W₂.unop (V j)).op
                    (G.presheaf.map g (glueFun W₁.unop t))
                erw [hglueSpec W₂.unop (F'.presheaf.map g t) j]
                have hle : W₂.unop ⊓ V j ≤ W₁.unop ⊓ V j := inf_le_inf_right (V j) g.unop.le
                have hfac : G.presheaf.map (Opens.infLELeft W₂.unop (V j)).op
                    (G.presheaf.map g (glueFun W₁.unop t)) =
                    G.presheaf.map (homOfLE hle).op
                      (G.presheaf.map (Opens.infLELeft W₁.unop (V j)).op (glueFun W₁.unop t)) := by
                  rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp,
                    ← ConcreteCategory.comp_apply, ← G.presheaf.map_comp]
                  rfl
                rw [hfac]
                erw [hglueSpec W₁.unop t j]
                dsimp only [locSec]
                rw [G.map_smul]
                congr 1
                let sj : Γ(G, V j) := ψ.app (U j) (basisTwistSection 𝒜 d (xs j) (hxs j))
                change G.presheaf.map (Opens.infLERight W₂.unop (V j)).op sj =
                  G.presheaf.map (homOfLE hle).op (G.presheaf.map (Opens.infLERight W₁.unop (V j)).op sj)
                rw [← ConcreteCategory.comp_apply, ← G.presheaf.map_comp]
                rfl } }
      refine ⟨φ, ?_⟩
      apply Scheme.Modules.hom_ext
      intro W
      ext t
      refine TopCat.Sheaf.eq_of_locally_eq' Gsh (fun j => (i ⁻¹ᵁ W) ⊓ V j) (i ⁻¹ᵁ W)
        (fun j => Opens.infLELeft (i ⁻¹ᵁ W) (V j)) (hcovW (i ⁻¹ᵁ W)) _ _ fun j => ?_
      change G.presheaf.map (Opens.infLELeft (i ⁻¹ᵁ W) (V j)).op
          (glueFun (i ⁻¹ᵁ W) (α.app W t)) =
        G.presheaf.map (Opens.infLELeft (i ⁻¹ᵁ W) (V j)).op (ψ.app W t)
      erw [hglueSpec (i ⁻¹ᵁ W) (α.app W t) j]
      dsimp only [locSec]
      have hdecomp : coeffOfTwist 𝒜 d (xs j) (hxs j)
            (F.presheaf.map (Opens.infLELeft W (U j)).op t) •
          (F.presheaf.map (Opens.infLERight W (U j)).op
            (basisTwistSection 𝒜 d (xs j) (hxs j))) =
          F.presheaf.map (Opens.infLELeft W (U j)).op t :=
        smul_basisTwistSection_eq 𝒜 d (xs j) (hxs j) (Opens.infLERight W (U j))
          (F.presheaf.map (Opens.infLELeft W (U j)).op t)
      have hnatψ1 : ψ.app (W ⊓ U j) (F.presheaf.map (Opens.infLELeft W (U j)).op t) =
          G.presheaf.map (Opens.infLELeft (i ⁻¹ᵁ W) (V j)).op (ψ.app W t) :=
        sheafHom_naturality_apply ψ (Opens.infLELeft W (U j)) t
      have hnatψ2 : ψ.app (W ⊓ U j)
          (F.presheaf.map (Opens.infLERight W (U j)).op
            (basisTwistSection 𝒜 d (xs j) (hxs j))) =
          G.presheaf.map (Opens.infLERight (i ⁻¹ᵁ W) (V j)).op
            (ψ.app (U j) (basisTwistSection 𝒜 d (xs j) (hxs j))) :=
        sheafHom_naturality_apply ψ (Opens.infLERight W (U j))
          (basisTwistSection 𝒜 d (xs j) (hxs j))
      rw [← hnatψ1, ← hdecomp, Scheme.Modules.Hom.app_smul, hnatψ2]
      have hcoeff_eq :
          coeffOfTwist ℬ d (π (xs j)) (hxsB j)
            (F'.presheaf.map (Opens.infLELeft (i ⁻¹ᵁ W) (V j)).op (α.app W t)) =
          (i.app (W ⊓ U j)).hom
            (coeffOfTwist 𝒜 d (xs j) (hxs j)
              (F.presheaf.map (Opens.infLELeft W (U j)).op t)) := by
        apply Subtype.ext
        funext y
        apply HomogeneousLocalization.val_injective
        have hpA : (xs j) ^ d ∈ 𝒜 d := by
          simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded d (hxs j)
        have hpB : (π (xs j)) ^ d ∈ ℬ d := by
          simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded d (hxsB j)
        change (mulHomogAtPrime ℬ d ((π (xs j)) ^ d) hpB y.1
            ((α.app W t).1 ⟨y.1, y.2.1⟩)).val =
          (HomogeneousLocalization.localRingHom π _ y.1.asHomogeneousIdeal.toIdeal rfl
            (mulHomogAtPrime 𝒜 d ((xs j) ^ d) hpA (ProjectiveSpectrum.comap π hπirr y.1)
              (t.1 ⟨ProjectiveSpectrum.comap π hπirr y.1, y.2.1⟩))).val
        rw [val_mulHomogAtPrime]
        erw [HomogeneousLocalization.val_localRingHom]
        erw [val_mulHomogAtPrime 𝒜 d ((xs j) ^ d) hpA]
        erw [map_mul, Localization.localRingHom_mk]
        simp only [map_pow, Submonoid.coe_one, map_one]
        rfl
      exact congrArg
        (fun (c : Γ(AlgebraicGeometry.Proj ℬ, (i ⁻¹ᵁ W) ⊓ V j)) =>
          c • G.presheaf.map (Opens.infLERight (i ⁻¹ᵁ W) (V j)).op
            (ψ.app (U j) (basisTwistSection 𝒜 d (xs j) (hxs j)))) hcoeff_eq
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let hom : (Scheme.Modules.pullback i).obj F ⟶ F' := (adj.homEquiv F F').symm α
  let inv : F' ⟶ (Scheme.Modules.pullback i).obj F :=
    Classical.choose ((hbij ((Scheme.Modules.pullback i).obj F)).2 (adj.unit.app F))
  have hinv_spec : α ≫ (Scheme.Modules.pushforward i).map inv = adj.unit.app F :=
    Classical.choose_spec ((hbij ((Scheme.Modules.pullback i).obj F)).2 (adj.unit.app F))
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (adj.homEquiv F ((Scheme.Modules.pullback i).obj F)).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, hinv_spec,
      Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  · apply (hbij F').1
    change α ≫ (Scheme.Modules.pushforward i).map (inv ≫ hom) =
      α ≫ (Scheme.Modules.pushforward i).map (𝟙 F')
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hinv_spec,
      CategoryTheory.Functor.map_id, Category.comp_id]
    have heq := adj.homEquiv_unit F F' hom
    simpa [hom] using heq.symm

end Helpers

end OMA.P_mo_116352_c2

theorem OMA.solution : type_of% @OMA.S_mo_116352_c2.main := by
  constructor
  · intro k _ N fs f _ hX
    refine ⟨((isWeaklyRegular_append_iff _ fs [f]).mp hX.toIsWeaklyRegular).1, ?_⟩
    intro h
    apply hX.top_ne_smul
    rw [Ideal.ofList_append]
    exact le_antisymm (h.trans_le (Submodule.smul_mono_left le_sup_left)) le_top
  · intro k _ N fs f hH hX d _ hf
    let S := MvPolynomial (Fin (N + 1)) k
    let 𝒮 := mvPolyGrading k N
    let Iprev := homIdealOfList N fs (fun g hg =>
      let ⟨_, d', _, hd'⟩ := hH g (List.mem_append_left [f] hg); ⟨d', hd'⟩)
    let Icurr := homIdealOfList N (fs ++ [f]) (fun g hg =>
      let ⟨_, d', _, hd'⟩ := hH g hg; ⟨d', hd'⟩)
    have hI : Iprev ≤ Icurr := by
      change Ideal.ofList fs ≤ Ideal.ofList (fs ++ [f])
      rw [Ideal.ofList_append]
      exact le_sup_left
    let 𝒜 := quotGrading 𝒮 Iprev
    let ℬ := quotGrading 𝒮 Icurr
    let π := quotFactorHom 𝒮 hI
    have hπsurj : Function.Surjective π := Ideal.Quotient.factor_surjective hI
    have hπirr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map π := by
      intro y hy
      obtain ⟨x, rfl⟩ := hπsurj y
      have hdec : (DirectSum.decompose ℬ (π x) 0).1 = 0 := by
        simpa [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] using hy
      have h0 : π (DirectSum.decompose 𝒜 x 0).1 = 0 := by
        rwa [π.map_directSumDecompose]
      have hrem : x - (DirectSum.decompose 𝒜 x 0).1 ∈ HomogeneousIdeal.irrelevant 𝒜 := by
        rw [HomogeneousIdeal.mem_irrelevant_iff, map_sub, GradedRing.proj_apply,
          GradedRing.proj_apply]
        have hsame : (DirectSum.decompose 𝒜 (DirectSum.decompose 𝒜 x 0).1 0).1 =
            (DirectSum.decompose 𝒜 x 0).1 :=
          DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 x 0).2
        rw [hsame, sub_self]
      have heq : π x = π (x - (DirectSum.decompose 𝒜 x 0).1) := by
        rw [map_sub, h0, sub_zero]
      rw [heq]
      exact Ideal.mem_map_of_mem _ hrem
    let fbar : S ⧸ Iprev.toIdeal := Ideal.Quotient.mk Iprev.toIdeal f
    have hfbar : fbar ∈ 𝒜 d := ⟨f, hf, rfl⟩
    have hreg : IsSMulRegular (S ⧸ Iprev.toIdeal) fbar := by
      have hw : IsWeaklyRegular (S ⧸ (Ideal.ofList fs • (⊤ : Submodule S S))) [f] :=
        ((isWeaklyRegular_append_iff S fs [f]).mp hX.toIsWeaklyRegular).2
      rw [isWeaklyRegular_singleton_iff] at hw
      intro a b hab
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hsm : (Ideal.ofList fs • (⊤ : Submodule S S)) = Ideal.ofList fs := by
        simp
      have hq : f • (Submodule.Quotient.mk (p := Ideal.ofList fs • (⊤ : Submodule S S)) p) =
          f • (Submodule.Quotient.mk (p := Ideal.ofList fs • (⊤ : Submodule S S)) q) := by
        change Submodule.Quotient.mk (f * p) = Submodule.Quotient.mk (f * q)
        rw [Submodule.Quotient.eq, hsm]
        have : Ideal.Quotient.mk Iprev.toIdeal (f * p) = Ideal.Quotient.mk Iprev.toIdeal (f * q) := by
          simpa [fbar, map_mul] using hab
        exact Ideal.Quotient.eq.mp this
      have heq := hw hq
      rw [Submodule.Quotient.eq, hsm] at heq
      exact Ideal.Quotient.eq.mpr heq
    have hker : RingHom.ker π.toRingHom = Ideal.span {fbar} := by
      ext x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk Icurr.toIdeal p = 0 ↔
        Ideal.Quotient.mk Iprev.toIdeal p ∈ Ideal.span {fbar}
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      change p ∈ Ideal.ofList (fs ++ [f]) ↔ _
      rw [Ideal.ofList_append, Ideal.ofList_singleton, Submodule.mem_sup]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        rw [Ideal.mem_span_singleton] at hv
        rcases hv with ⟨q, rfl⟩
        refine ⟨Ideal.Quotient.mk Iprev.toIdeal q, ?_⟩
        change Ideal.Quotient.mk Iprev.toIdeal (u + f * q) =
          Ideal.Quotient.mk Iprev.toIdeal f * Ideal.Quotient.mk Iprev.toIdeal q
        have hu' : u ∈ Iprev.toIdeal := hu
        rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hu', zero_add]
      · rintro ⟨qbar, hqbar⟩
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective qbar
        have hsub : p - f * q ∈ Ideal.ofList fs := by
          have : Ideal.Quotient.mk Iprev.toIdeal p = Ideal.Quotient.mk Iprev.toIdeal (f * q) := by
            simpa [fbar, map_mul] using hqbar
          exact Ideal.Quotient.eq.mp this
        refine ⟨p - f * q, hsub, f * q, Ideal.mem_span_singleton.mpr ⟨q, rfl⟩, by ring⟩
    let xs : Fin (N + 1) → S ⧸ Iprev.toIdeal := fun j =>
      Ideal.Quotient.mk Iprev.toIdeal (MvPolynomial.X j)
    have hxs : ∀ j, xs j ∈ 𝒜 1 := fun j => ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X k j, rfl⟩
    have hcover : ⨆ j, ProjectiveSpectrum.basicOpen ℬ (π (xs j)) = ⊤ := by
      refine le_antisymm le_top fun y _ => ?_
      rw [Opens.mem_iSup]
      by_contra h
      push Not at h
      refine y.not_irrelevant_le fun b hb => ?_
      classical
      rw [← DirectSum.sum_support_decompose ℬ b]
      refine y.asHomogeneousIdeal.toIdeal.sum_mem fun m hm => ?_
      by_cases hm0 : m = 0
      · subst hm0
        have h0 : DirectSum.decompose ℬ b 0 = 0 := by
          simpa [HomogeneousIdeal.mem_irrelevant_iff] using hb
        simp [h0]
      · rcases (DirectSum.decompose ℬ b m).2 with ⟨p, hp, hp_eq⟩
        rw [← hp_eq]
        have hp_ideal : p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin (N + 1) → S)) := by
          rw [p.as_sum]
          refine Ideal.sum_mem _ fun e he => ?_
          have hdeg : Finsupp.weight 1 e = m := hp (MvPolynomial.mem_support_iff.mp he)
          have hne : e ≠ 0 := by
            intro h0
            rw [h0, map_zero] at hdeg
            exact hm0 hdeg.symm
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hne
          have hj_pos : 1 ≤ e j := Nat.one_le_iff_ne_zero.mpr hj
          have hmon : MvPolynomial.monomial e (MvPolynomial.coeff e p) =
              MvPolynomial.monomial (e - Finsupp.single j 1) (MvPolynomial.coeff e p) *
                MvPolynomial.X j := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
            congr 2
            apply Finsupp.ext
            intro i
            by_cases hij : i = j
            · subst hij
              simp [Nat.sub_add_cancel hj_pos]
            · simp [hij]
          rw [hmon]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
        have hmap_le : (Ideal.span (Set.range (MvPolynomial.X : Fin (N + 1) → S))).map
            (Ideal.Quotient.mk Icurr.toIdeal) ≤ y.asHomogeneousIdeal.toIdeal := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          exact not_not.mp (h j)
        exact hmap_le (Ideal.mem_map_of_mem _ hp_ideal)
    have e₁ : negTwistingSheaf 𝒜 d ≅ idealSheaf (closedImmersion N fs f hH) :=
      OMA.P_mo_116352_c2.twistingIsoIdealSheaf 𝒜 ℬ d π hπsurj hπirr fbar hfbar hreg hker
    have e₂ : (Scheme.Modules.pullback (closedImmersion N fs f hH)).obj (negTwistingSheaf 𝒜 d) ≅
        negTwistingSheaf ℬ d :=
      OMA.P_mo_116352_c2.pullbackTwistingIso 𝒜 ℬ d π hπirr xs hxs hcover
    exact ⟨((Scheme.Modules.pullback (closedImmersion N fs f hH)).mapIso e₁.symm).trans e₂⟩
