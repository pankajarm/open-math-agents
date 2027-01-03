import OMAStatements.S_mo_242009_c2

/-
Proof of mo-242009-c2 (all three parts of https://mathoverflow.net/questions/242009,
asked by gradstudent).
Credit: @pankajarm (this -c2 edition); extending and adapting @evnsnclr
(parent statement PR 240403 and parent proof on main, PR 245780; no shorteners on main).

Live review status of parent mo-242009: absent from open_review.json; listed in
community_review.json under known (2027-01-01, issue 269434, reported by @CydeWeys and
confirmed by @Cameron-Lyons and @eltociear), noting that OMA.S_mo_242009.main formalized
only Part (1) and omitted Parts (2) and (3).
-/

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry
open OMA.S_mo_242009_c2

namespace OMA

private lemma complement_inter_eq_basicOpen {X : Scheme} (K : X.IdealSheafData)
    (U : X.affineOpens) (a : Γ(X, U)) (ha : K.ideal U = Ideal.span {a}) :
    (K.support.compl : X.Opens) ⊓ U.1 = X.basicOpen a := by
  ext x
  change (x ∉ K.support ∧ x ∈ U.1) ↔ x ∈ X.basicOpen a
  by_cases hx : x ∈ U.1
  · simp [hx, K.mem_support_iff_of_mem hx, ha, X.zeroLocus_span, X.zeroLocus_singleton]
  · simp [hx, show x ∉ X.basicOpen a from fun h ↦ hx (X.basicOpen_le a h)]

private lemma cartier_complement_affine {X : Scheme} {K : X.IdealSheafData}
    (hK : IsEffectiveCartierIdeal K) : IsAffineHom (Scheme.Opens.ι (X := X) K.support.compl) := by
  let V : X.Opens := K.support.compl
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨U, hx, a, _, ha⟩ := hK x
  refine ⟨U.1, hx, U.2, ?_⟩
  have hImage : V.ι ''ᵁ V.ι ⁻¹ᵁ U.1 = X.basicOpen a := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact complement_inter_eq_basicOpen K U a ha
  have hAffine : IsAffineOpen (V.ι ''ᵁ V.ι ⁻¹ᵁ U.1) := hImage ▸ (U.2.basicOpen a)
  let : IsAffine (V.ι ''ᵁ V.ι ⁻¹ᵁ U.1).toScheme := hAffine
  exact IsAffine.of_isIso (V.ι.isoImage (V.ι ⁻¹ᵁ U.1)).hom

private lemma cartier_complement_ker {X : Scheme} {K : X.IdealSheafData}
    (hK : IsEffectiveCartierIdeal K) : (Scheme.Opens.ι (X := X) K.support.compl).ker = ⊥ := by
  let V : X.Opens := K.support.compl
  choose U hx a ha hgen using hK
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U ?_ (fun x ↦ ?_)
  · exact top_unique (fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
  · refine le_antisymm (fun z hz ↦ ?_) bot_le
    have hz0 := RingHom.mem_ker.mp (V.ι.ideal_ker_le (U x) hz)
    have hImage : V.ι ''ᵁ V.ι ⁻¹ᵁ (U x).1 = X.basicOpen (a x) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact complement_inter_eq_basicOpen K (U x) (a x) (hgen x)
    have hInj (W : X.Opens) (e : W = X.basicOpen (a x)) (hle : W ≤ (U x).1) :
        Function.Injective (X.presheaf.map (homOfLE hle).op) := by
      subst W
      let := (U x).2.isLocalization_basicOpen (a x)
      exact IsLocalization.injective _ (Submonoid.powers_le.mpr (ha x))
    have hle : V.ι ''ᵁ V.ι ⁻¹ᵁ (U x).1 ≤ (U x).1 :=
      Set.image_preimage_subset V.ι (U x).1.1
    have happ : V.ι.app (U x).1 ≫ (V.ι.appIso (V.ι ⁻¹ᵁ (U x).1)).inv =
        X.presheaf.map (homOfLE hle).op := V.ι.app_appIso_inv _
    have hres : (X.presheaf.map (homOfLE hle).op) z = 0 := by
      rw [← happ]
      change (V.ι.appIso _).inv.hom ((V.ι.app _).hom z) = 0
      rw [hz0, map_zero]
    have hz' : z = 0 := (hInj _ hImage _).eq_iff.mp (by simpa using hres)
    simp [hz']

private lemma ker_pushout {A R S T : CommRingCat}
    {f : A ⟶ R} {g : A ⟶ S} {i : R ⟶ T} {j : S ⟶ T}
    (h : IsPushout f g i j) (hg : Function.Surjective g.hom) :
    RingHom.ker i.hom = (RingHom.ker g.hom).map f.hom := by
  let I := (RingHom.ker g.hom).map f.hom
  let q := Ideal.Quotient.mk I
  have hq : RingHom.ker g.hom ≤ RingHom.ker (q.comp f.hom) := by
    intro x hx
    exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  let v := g.hom.liftOfSurjective hg ⟨q.comp f.hom, hq⟩
  have hcomm : f ≫ CommRingCat.ofHom q = g ≫ CommRingCat.ofHom v := by
    apply CommRingCat.hom_ext
    exact (RingHom.liftOfSurjective_comp g.hom hg ⟨q.comp f.hom, hq⟩).symm
  apply le_antisymm
  · intro x hx
    have he := DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (h.inl_desc _ _ hcomm)) x
    change (h.desc _ _ hcomm).hom (i.hom x) = q x at he
    rw [RingHom.mem_ker.mp hx, map_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    apply RingHom.mem_ker.mpr
    have hw : i.hom (f.hom x) = j.hom (g.hom x) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w) x
    rw [hw, RingHom.mem_ker.mp hx, map_zero]

private lemma ideal_comap_closed {X Y : Scheme} (K : Y.IdealSheafData) (f : X ⟶ Y)
    [IsClosedImmersion f] (U : Y.affineOpens) :
    (K.comap f).ideal ⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩ = (K.ideal U).map (f.app U).hom := by
  let c := K.subschemeι
  let g := pullback.fst f c
  let h := pullback.snd f c
  have H : IsPullback g h f c := IsPullback.of_hasPullback _ _
  have e : g ⁻¹ᵁ f ⁻¹ᵁ U.1 = (g ⁻¹ᵁ f ⁻¹ᵁ U.1) ⊓ (h ⁻¹ᵁ c ⁻¹ᵁ U.1) := by
    rw [← Scheme.Hom.comp_preimage g f, ← Scheme.Hom.comp_preimage h c, H.w, inf_idem]
  have hsec := (isIso_pushoutSection_iff H le_rfl le_rfl e).mp
    (isIso_pushoutSection_of_isAffineOpen H le_rfl le_rfl e U.2 (U.2.preimage c) (U.2.preimage f))
  have hsec' : IsPushout (f.app U) (c.app U) (g.app (f ⁻¹ᵁ U.1))
      (h.appLE (c ⁻¹ᵁ U.1) (g ⁻¹ᵁ f ⁻¹ᵁ U.1) (e.trans_le inf_le_right)) := by
    simpa only [Scheme.Hom.appLE_eq_app] using hsec
  change g.ker.ideal _ = _
  rw [Scheme.Hom.ker_apply, ker_pushout hsec' (c.app_surjective U.1 U.2)]
  rw [← Scheme.Hom.ker_apply c U]
  simp [c]

private lemma isUnit_of_basicOpen_eq {X : Scheme} {U : X.Opens}
    (a : Γ(X, U)) (ha : X.basicOpen a = U) : IsUnit a := by
  have h (W : X.Opens) (e : W = X.basicOpen a) (hle : W ≤ U) :
      IsUnit ((X.presheaf.map (homOfLE hle).op) a) := by
    subst W
    exact X.toRingedSpace.isUnit_res_basicOpen a
  simpa using h U ha.symm le_rfl

private lemma cartier_on_closure {X : Scheme} (L K : X.IdealSheafData)
    (hK : IsEffectiveCartierIdeal K) :
    IsEffectiveCartierIdeal
      (K.comap (((L.comap (Scheme.Opens.ι (X := X) K.support.compl)).map
        (Scheme.Opens.ι (X := X) K.support.compl)).subschemeι)) := by
  let V : X.Opens := K.support.compl
  let f := (L.comap V.ι).subschemeι ≫ V.ι
  change IsEffectiveCartierIdeal (K.comap f.imageι)
  let : IsAffineHom V.ι := cartier_complement_affine hK
  have : QuasiCompact f := by dsimp only [f]; infer_instance
  intro x
  obtain ⟨U, hx, a, _, hgen⟩ := hK (f.imageι x)
  let W : f.image.affineOpens := ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩
  let b : Γ(f.image, W) := f.imageι.app U a
  have hbasic : f ⁻¹ᵁ X.basicOpen a = f ⁻¹ᵁ U.1 := by
    rw [← complement_inter_eq_basicOpen K U a hgen]
    ext y
    change (f y ∈ V ∧ f y ∈ U.1) ↔ f y ∈ U.1
    have hy : f y ∈ V := by
      change V.ι ((L.comap V.ι).subschemeι y) ∈ V
      exact ((L.comap V.ι).subschemeι y).2
    simp [hy]
  have hunit : IsUnit (f.app U a) :=
    isUnit_of_basicOpen_eq _ ((Scheme.preimage_basicOpen f a).symm.trans hbasic)
  have hb : IsUnit (f.toImage.app W b) := by
    change IsUnit ((f.imageι.app U.1 ≫ f.toImage.app W.1).hom a)
    rw [← Scheme.Hom.comp_app, Scheme.Hom.congr_app f.toImage_imageι U.1]
    have he : f ⁻¹ᵁ U.1 = (f.toImage ≫ f.imageι) ⁻¹ᵁ U.1 :=
      congrArg (fun g ↦ g ⁻¹ᵁ U.1) f.toImage_imageι.symm
    exact hunit.map (((L.comap V.ι).subscheme).presheaf.map (eqToHom he).op).hom
  refine ⟨W, hx, b, ?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_left]
    intro z hz
    apply f.toImage_app_injective U
    rw [map_zero]
    apply mem_nonZeroDivisors_iff_left.mp hb.mem_nonZeroDivisors
    rw [← map_mul, hz, map_zero]
  · change (K.comap f.imageι).ideal ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩ = Ideal.span {b}
    rw [ideal_comap_closed, hgen, Ideal.map_span, Set.image_singleton]

private lemma comap_eq_bot_iff {X Y : Scheme} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    I.comap f = ⊥ ↔ I ≤ f.ker := by
  rw [← le_bot_iff, ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]

private lemma center_comap {X Y Z : Scheme} (j : Y ⟶ X) (k : Z ⟶ Y)
    [IsClosedImmersion j] [IsClosedImmersion k] : (k ≫ j).ker.comap j = k.ker := by
  have h : IsPullback k (𝟙 Z) j (k ≫ j) := .of_vert_isIso_mono ⟨by simp⟩
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  exact (Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom _).symm.trans
    (congrArg Scheme.Hom.ker h.isoPullback_hom_fst)

private lemma closure_le_ker {B T : Scheme} (L K : B.IdealSheafData) (g : T ⟶ B)
    (hL : L ≤ g.ker) (hK : IsEffectiveCartierIdeal (K.comap g)) :
    (L.comap (Scheme.Opens.ι (X := B) K.support.compl)).map (Scheme.Opens.ι (X := B) K.support.compl) ≤ g.ker := by
  let U : B.Opens := K.support.compl
  let V : T.Opens := (K.comap g).support.compl
  have hRange : Set.range (V.ι ≫ g) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hx := x.2
    change ¬ x.1 ∈ (K.comap g).support at hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  let a := IsOpenImmersion.lift U.ι (V.ι ≫ g) hRange
  have ha : a ≫ U.ι = V.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have haL : L.comap U.ι ≤ a.ker := by
    apply (comap_eq_bot_iff _ _).mp
    rw [← Scheme.IdealSheafData.comap_comp, ha, Scheme.IdealSheafData.comap_comp,
      (comap_eq_bot_iff _ _).mpr hL, Scheme.IdealSheafData.comap_bot]
  calc
    (L.comap U.ι).map U.ι ≤ a.ker.map U.ι :=
      Scheme.IdealSheafData.map_mono _ haL
    _ = g.ker := by
      rw [Scheme.IdealSheafData.map_ker, ha, Scheme.Hom.ker_comp,
        show V.ι.ker = ⊥ from cartier_complement_ker hK, Scheme.IdealSheafData.map_bot]

private lemma strict_transform_blowup {X Y Z B : Scheme} (j : Y ⟶ X) (k : Z ⟶ Y)
    [IsClosedImmersion j] [IsClosedImmersion k] (π : B ⟶ X)
    (hπ : IsBlowup π (k ≫ j).ker) :
    ∃ q : (strictTransformIdeal π j.ker (k ≫ j).ker).subscheme ⟶ Y,
      q ≫ j = (strictTransformIdeal π j.ker (k ≫ j).ker).subschemeι ≫ π ∧
      IsBlowup q k.ker := by
  let L := j.ker.comap π
  let K := (k ≫ j).ker.comap π
  let U : B.Opens := K.support.compl
  let I := (L.comap U.ι).map U.ι
  let d := I.subschemeι
  have hLd : L ≤ d.ker := by
    rw [I.ker_subschemeι]
    exact L.le_map_comap U.ι
  have hjd : j.ker ≤ (d ≫ π).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le]
    exact hLd
  let q := IsClosedImmersion.lift j (d ≫ π) hjd
  have hq : q ≫ j = d ≫ π := IsClosedImmersion.lift_fac _ _ _
  have hKq : k.ker.comap q = K.comap d := by
    rw [← center_comap j k, ← Scheme.IdealSheafData.comap_comp, hq,
      Scheme.IdealSheafData.comap_comp]
  change ∃ q : I.subscheme ⟶ Y, q ≫ j = d ≫ π ∧ IsBlowup q k.ker
  refine ⟨q, hq, ⟨?_, ?_⟩⟩
  · rw [hKq]
    exact cartier_on_closure L K hπ.1
  · intro T f hf
    have hfX : IsEffectiveCartierIdeal ((k ≫ j).ker.comap (f ≫ j)) := by
      simpa only [Scheme.IdealSheafData.comap_comp, center_comap j k] using hf
    obtain ⟨g, hg, hgUnique⟩ := hπ.2 T (f ≫ j) hfX
    have hLg : L ≤ g.ker := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_ker, hg]
      exact Scheme.Hom.le_ker_comp f j
    have hKg : IsEffectiveCartierIdeal (K.comap g) := by
      dsimp only [K]
      rw [← Scheme.IdealSheafData.comap_comp, hg]
      exact hfX
    have hdg : d.ker ≤ g.ker := by
      rw [I.ker_subschemeι]
      exact closure_le_ker L K g hLg hKg
    let a := IsClosedImmersion.lift d g hdg
    have ha : a ≫ d = g := IsClosedImmersion.lift_fac _ _ _
    have haf : a ≫ q = f := by
      rw [← cancel_mono j, Category.assoc, hq, ← Category.assoc, ha, hg]
    refine ⟨a, haf, fun b hb ↦ ?_⟩
    rw [← cancel_mono d, ha]
    apply hgUnique
    rw [Category.assoc, ← hq, ← Category.assoc, hb]

section SmoothDivisor
open Polynomial

/-- Membership in `(I.map C ⊔ span {X}) ^ n` is characterized by `coeff j ∈ I ^ (n - j)` for `j < n`. -/
private lemma mem_pow_map_C_sup_span_X_iff {S : Type*} [CommRing S] (I : Ideal S) (n : ℕ) (p : S[X]) :
    p ∈ (I.map C ⊔ Ideal.span {X}) ^ n ↔ ∀ j < n, p.coeff j ∈ I ^ (n - j) := by
  let K : Ideal S[X] := I.map C ⊔ Ideal.span {X}
  change p ∈ K ^ n ↔ _
  constructor
  · intro hp
    induction n generalizing p with
    | zero => intro j hj; omega
    | succ n ih =>
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on hp (fun a ha b hb ↦ ?_) (fun x y hx hy j hj ↦ ?_)
      · rw [Submodule.mem_sup] at hb
        obtain ⟨b1, hb1, b2, hb2, rfl⟩ := hb
        intro j hj
        rw [mul_add, coeff_add]
        apply Ideal.add_mem
        · have hb1_coeff : ∀ r, b1.coeff r ∈ I := fun r ↦ Ideal.mem_map_C_iff.mp hb1 r
          rw [coeff_mul]
          apply Ideal.sum_mem
          intro x hx
          have hx' : x.1 + x.2 = j := by simpa using hx
          by_cases hx1 : x.1 < n
          · have h1 : a.coeff x.1 ∈ I ^ (n - x.1) := ih a ha x.1 hx1
            have h2 : b1.coeff x.2 ∈ I := hb1_coeff x.2
            have hmul : a.coeff x.1 * b1.coeff x.2 ∈ I ^ (n - x.1) * I :=
              Ideal.mul_mem_mul h1 h2
            rw [← pow_succ] at hmul
            exact Ideal.pow_le_pow_right (by omega) hmul
          · have h2 : b1.coeff x.2 ∈ I := hb1_coeff x.2
            have h2' : b1.coeff x.2 ∈ I ^ (n + 1 - j) :=
              Ideal.pow_le_pow_right (by omega) (by simpa using h2 : b1.coeff x.2 ∈ I ^ 1)
            exact Ideal.mul_mem_left _ _ h2'
        · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hb2
          have haq : a * q ∈ K ^ n := Ideal.mul_mem_right q (K ^ n) ha
          have hmul_eq : a * (X * q) = (a * q) * X := by ring
          rw [hmul_eq]
          cases j with
          | zero => simp
          | succ j =>
            rw [coeff_mul_X]
            simpa [Nat.succ_sub_succ] using ih (a * q) haq j (by omega)
      · rw [coeff_add]
        exact Ideal.add_mem _ (hx j hj) (hy j hj)
  · induction n generalizing p with
    | zero => intro _; simp
    | succ n ih =>
      intro hp
      have hdecomp : p = C (p.coeff 0) + X * p.divX := by
        ext j
        cases j with
        | zero => simp
        | succ j => simp [coeff_X_mul]
      rw [hdecomp]
      apply Ideal.add_mem
      · have h0 : p.coeff 0 ∈ I ^ (n + 1) := by simpa using hp 0 (Nat.succ_pos n)
        have hC : C (p.coeff 0) ∈ (I.map C) ^ (n + 1) := by
          rw [← Ideal.map_pow]
          exact Ideal.mem_map_of_mem C h0
        have hmono : (I.map C) ^ (n + 1) ≤ K ^ (n + 1) := by
          have : I.map C ≤ K := le_sup_left
          exact pow_le_pow_left' this (n + 1)
        exact hmono hC
      · have hdiv : p.divX ∈ K ^ n := ih p.divX fun j hj ↦ by
          rw [coeff_divX]
          simpa [Nat.succ_sub_succ] using hp (j + 1) (by omega)
        have hX : X ∈ K := Ideal.mem_sup_right (Ideal.subset_span rfl)
        rw [pow_succ']
        exact Ideal.mul_mem_mul hX hdiv

/-- If `f` is a non-zero-divisor in a `ℂ`-algebra `R` such that `R ⧸ (f)` is formally smooth
over `ℂ`, and `I` is any ideal of `R` containing `f`, then `f * c ∈ I ^ k → c ∈ I ^ (k - 1)`
for all `k ≥ 1`. -/
private lemma mem_pow_pred_of_mul_mem_pow
    {R : Type*} [CommRing R] [Algebra ℂ R]
    {f : R} (hf : f ∈ nonZeroDivisors R)
    [Algebra.FormallySmooth ℂ (R ⧸ Ideal.span {f})]
    {I : Ideal R} (hfI : f ∈ I)
    {k : ℕ} (hk : 1 ≤ k) {c : R} (hc : f * c ∈ I ^ k) :
    c ∈ I ^ (k - 1) := by
  let S := R ⧸ Ideal.span {f}
  let qf : R →ₐ[ℂ] S := Ideal.Quotient.mkₐ ℂ (Ideal.span {f})
  let qfk : R →ₐ[ℂ] R ⧸ Ideal.span {f ^ k} := Ideal.Quotient.mkₐ ℂ (Ideal.span {f ^ k})
  let J : Ideal (R ⧸ Ideal.span {f ^ k}) := Ideal.span {qfk f}
  have hJnil : IsNilpotent J := by
    refine ⟨k, ?_⟩
    rw [Ideal.span_singleton_pow, ← map_pow, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hle : Ideal.span {f ^ k} ≤ Ideal.span {f} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self f (by omega)
  let proj : (R ⧸ Ideal.span {f ^ k}) →ₐ[ℂ] S :=
    Ideal.Quotient.liftₐ (Ideal.span {f ^ k}) qf fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)
  have hker_proj : RingHom.ker proj.toRingHom = J := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {f}) a = 0 ↔ qfk a ∈ Ideal.span {qfk f}
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨qfk r, by rw [map_mul]⟩
    · rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : a - f * r ∈ Ideal.span {f ^ k} := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change qfk (a - f * r) = 0
        rw [map_sub, map_mul]
        exact sub_eq_zero.mpr hy
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (hle hsub)
      exact ⟨r + t, by linear_combination ht⟩
  let g : S →ₐ[ℂ] (R ⧸ Ideal.span {f ^ k}) ⧸ J :=
    Ideal.Quotient.liftₐ (Ideal.span {f}) ((Ideal.Quotient.mkₐ ℂ J).comp qfk) fun a ha ↦ by
      change (Ideal.Quotient.mk J) (qfk a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul]
      exact Ideal.mul_mem_right _ J (Ideal.subset_span rfl)
  obtain ⟨σ, hσ⟩ := Algebra.FormallySmooth.exists_lift J hJnil g
  have hσ_sec : ∀ a : R, proj (σ (qf a)) = qf a := by
    intro a
    have h1 : (Ideal.Quotient.mkₐ ℂ J) (σ (qf a)) = (Ideal.Quotient.mkₐ ℂ J) (qfk a) := by
      have := AlgHom.congr_fun hσ (qf a)
      exact this
    have hmem : σ (qf a) - qfk a ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr h1)
    rw [← hker_proj] at hmem
    have hzero : proj (σ (qf a) - qfk a) = 0 := hmem
    rw [map_sub] at hzero
    exact (sub_eq_zero.mp hzero).trans rfl
  let Φ : S[X] →+* R ⧸ Ideal.span {f ^ k} := eval₂RingHom σ.toRingHom (qfk f)
  have hΦ_surj : Function.Surjective Φ := by
    have hstep : ∀ m : ℕ, ∀ x : R ⧸ Ideal.span {f ^ k},
        ∃ p : S[X], x - Φ p ∈ Ideal.span {(qfk f) ^ m} := by
      intro m
      induction m with
      | zero => intro x; exact ⟨0, by simp⟩
      | succ m ih =>
        intro x
        obtain ⟨p, hp⟩ := ih x
        obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hp
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨p + C (qf a) * X ^ m, ?_⟩
        have hdiff : qfk a - σ (qf a) ∈ J := by
          rw [← hker_proj]
          change proj (qfk a - σ (qf a)) = 0
          rw [map_sub, hσ_sec]
          exact sub_self _
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hdiff
        rw [Ideal.mem_span_singleton]
        refine ⟨z, ?_⟩
        have hΦp : Φ (p + C (qf a) * X ^ m) = Φ p + σ (qf a) * (qfk f) ^ m := by
          simp [Φ, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow]
        rw [hΦp]
        calc x - (Φ p + σ (qf a) * (qfk f) ^ m)
            = (x - Φ p) - σ (qf a) * (qfk f) ^ m := by ring
          _ = (qfk f) ^ m * qfk a - σ (qf a) * (qfk f) ^ m := by rw [hy]; rfl
          _ = (qfk f) ^ m * (qfk a - σ (qf a)) := by ring
          _ = (qfk f) ^ m * (qfk f * z) := by rw [hz]
          _ = (qfk f) ^ (m + 1) * z := by ring
    intro x
    obtain ⟨p, hp⟩ := hstep k x
    have hfk0 : (qfk f) ^ k = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hfk0, Ideal.span_singleton_zero, Ideal.mem_bot] at hp
    exact ⟨p, (sub_eq_zero.mp hp).symm⟩
  have hΦ_ker : RingHom.ker Φ = Ideal.span {X ^ k} := by
    apply le_antisymm
    · intro p hp
      have hfk0 : ∀ i ≥ k, (qfk f) ^ i = 0 := by
        intro i hi
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr (pow_dvd_pow f hi))
      have hsum : ∑ i ∈ Finset.range k, σ (p.coeff i) * (qfk f) ^ i = 0 := by
        have h0 : eval₂ σ.toRingHom (qfk f) p = 0 := hp
        rw [← h0, eval₂_eq_sum_range' (f := σ.toRingHom) (x := qfk f) (p := p)
          (n := max k (p.natDegree + 1)) (by omega)]
        apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
        intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        rw [hfk0 i hi, mul_zero]
      have hcoeff : ∀ m ≤ k, ∀ j < m, p.coeff j = 0 := by
        intro m
        induction m with
        | zero => intro _ j hj; omega
        | succ m ih =>
          intro hm j hj
          by_cases hjm : j < m
          · exact ih (by omega) j hjm
          · have hj_eq : j = m := by omega
            subst j
            have hpow : ∀ i < m, p.coeff i = 0 := ih (by omega)
            choose b hb using fun i ↦ Ideal.Quotient.mk_surjective (σ (p.coeff i))
            have hsum_lift : qfk (∑ i ∈ Finset.range k, if i < m then 0 else b i * f ^ i) = 0 := by
              rw [map_sum, ← hsum]
              apply Finset.sum_congr rfl
              intro i _
              split_ifs with him
              · rw [hpow i him, map_zero, map_zero, zero_mul]
              · rw [map_mul, map_pow]; exact congrArg (· * (qfk f) ^ i) (hb i)
            have hmem_fk : (∑ i ∈ Finset.range k, if i < m then 0 else b i * f ^ i) ∈
                Ideal.span {f ^ k} := Ideal.Quotient.eq_zero_iff_mem.mp hsum_lift
            obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem_fk
            have hfact : f ^ m * (∑ i ∈ Finset.range k, if i < m then 0 else b i * f ^ (i - m)) =
                f ^ m * (f ^ (k - m) * r) := by
              rw [Finset.mul_sum, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
              rw [← hr]
              apply Finset.sum_congr rfl
              intro i _
              split_ifs with him
              · simp
              · have hle_im : m ≤ i := by omega
                calc f ^ m * (b i * f ^ (i - m)) = b i * (f ^ m * f ^ (i - m)) := by ring
                  _ = b i * f ^ (m + (i - m)) := by rw [pow_add]
                  _ = b i * f ^ i := by rw [Nat.add_sub_of_le hle_im]
            have hfm_nzd : f ^ m ∈ nonZeroDivisors R := pow_mem hf m
            have hcancel : (∑ i ∈ Finset.range k, if i < m then 0 else b i * f ^ (i - m)) =
                f ^ (k - m) * r := (mem_nonZeroDivisors_iff_left.mp hfm_nzd) _ (by
                  rw [mul_sub, hfact, sub_self]) |> sub_eq_zero.mp
            have hbm_mem : b m ∈ Ideal.span {f} := by
              have hsplit := Finset.add_sum_erase (Finset.range k)
                (fun i ↦ if i < m then (0 : R) else b i * f ^ (i - m))
                (a := m) (Finset.mem_range.mpr (by omega))
              simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at hsplit
              have hrhs : f ^ (k - m) * r ∈ Ideal.span {f} := by
                rw [Ideal.mem_span_singleton]
                exact dvd_mul_of_dvd_left (dvd_pow_self f (by omega)) r
              have hrest : (∑ i ∈ (Finset.range k).erase m,
                  if i < m then (0 : R) else b i * f ^ (i - m)) ∈ Ideal.span {f} := by
                apply Ideal.sum_mem
                intro i hi
                simp only [Finset.mem_erase, Finset.mem_range] at hi
                split_ifs with him
                · exact Ideal.zero_mem _
                · rw [Ideal.mem_span_singleton]
                  exact dvd_mul_of_dvd_right (dvd_pow_self f (by omega)) (b i)
              have heq : b m = f ^ (k - m) * r -
                  ∑ i ∈ (Finset.range k).erase m, if i < m then 0 else b i * f ^ (i - m) := by
                linear_combination hcancel + hsplit
              rw [heq]
              exact Ideal.sub_mem _ hrhs hrest
            have hproj_bm : proj (σ (p.coeff m)) = 0 := by
              rw [← hb m]
              exact Ideal.Quotient.eq_zero_iff_mem.mpr hbm_mem
            obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (p.coeff m)
            rw [← ha] at hproj_bm ⊢
            exact (hσ_sec a).symm.trans hproj_bm
      rw [Ideal.mem_span_singleton]
      exact X_pow_dvd_iff.mpr (hcoeff k le_rfl)
    · rw [Ideal.span_singleton_le_iff_mem]
      change eval₂ σ.toRingHom (qfk f) (X ^ k) = 0
      rw [eval₂_X_pow, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let Ibar : Ideal S := I.map qf.toRingHom
  let K : Ideal S[X] := Ibar.map C ⊔ Ideal.span {X}
  have hΦ_K : K.map Φ = I.map qfk.toRingHom := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      apply sup_le
      · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
        intro a ha
        change eval₂ σ.toRingHom (qfk f) (C (qf a)) ∈ I.map qfk.toRingHom
        rw [eval₂_C]
        have hdiff : σ (qf a) - qfk a ∈ J := by
          rw [← hker_proj]
          change proj (σ (qf a) - qfk a) = 0
          rw [map_sub, hσ_sec]
          exact sub_self _
        have hJ_le : J ≤ I.map qfk.toRingHom := by
          rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.mem_map_of_mem _ hfI
        simpa using Ideal.add_mem _ (hJ_le hdiff) (Ideal.mem_map_of_mem _ ha)
      · rw [Ideal.span_singleton_le_iff_mem]
        change eval₂ σ.toRingHom (qfk f) X ∈ I.map qfk.toRingHom
        rw [eval₂_X]
        exact Ideal.mem_map_of_mem _ hfI
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change qfk a ∈ K.map Φ
      have hdiff : qfk a - σ (qf a) ∈ J := by
        rw [← hker_proj]
        change proj (qfk a - σ (qf a)) = 0
        rw [map_sub, hσ_sec]
        exact sub_self _
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hdiff
      obtain ⟨q, rfl⟩ := hΦ_surj z
      have h1 : Φ (C (qf a) + X * q) = qfk a := by
        change eval₂ σ.toRingHom (qfk f) (C (qf a) + X * q) = qfk a
        rw [eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
        change σ (qf a) + qfk f * Φ q = qfk a
        linear_combination -hz
      rw [← h1]
      apply Ideal.mem_map_of_mem Φ
      apply Ideal.add_mem
      · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem C (Ideal.mem_map_of_mem _ ha))
      · exact Ideal.mem_sup_right (Ideal.mul_mem_right q _ (Ideal.subset_span rfl))
  obtain ⟨p, hp⟩ := hΦ_surj (qfk c)
  have hXp_mem : Φ (X * p) ∈ (K ^ k).map Φ := by
    rw [Ideal.map_pow, hΦ_K, ← Ideal.map_pow]
    have hmul : Φ (X * p) = qfk (f * c) := by
      rw [map_mul, hp, map_mul]
      change eval₂ σ.toRingHom (qfk f) X * qfk c = qfk f * qfk c
      rw [eval₂_X]
    rw [hmul]
    exact Ideal.mem_map_of_mem _ hc
  have hXp_K : X * p ∈ K ^ k := by
    have hX_mem : X ∈ K := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton X))
    have hker_le : RingHom.ker Φ ≤ K ^ k := by
      rw [hΦ_ker, Ideal.span_singleton_le_iff_mem]
      exact Ideal.pow_mem_pow hX_mem k
    obtain ⟨q, hqK, hqeq⟩ := (Ideal.mem_map_iff_of_surjective Φ hΦ_surj).mp hXp_mem
    have hsub : X * p - q ∈ RingHom.ker Φ := by
      change Φ (X * p - q) = 0
      rw [map_sub, hqeq, sub_self]
    simpa using Ideal.add_mem _ (hker_le hsub) hqK
  have hp_K : p ∈ K ^ (k - 1) := by
    rw [mem_pow_map_C_sup_span_X_iff] at hXp_K ⊢
    intro j hj
    have h1 := hXp_K (j + 1) (by omega)
    rw [coeff_X_mul] at h1
    have heq : k - (j + 1) = k - 1 - j := by omega
    rwa [heq] at h1
  have hqfk_c : qfk c ∈ (I ^ (k - 1)).map qfk.toRingHom := by
    have hmem : Φ p ∈ (K ^ (k - 1)).map Φ := Ideal.mem_map_of_mem Φ hp_K
    have hpow_eq : (K ^ (k - 1)).map Φ = (I ^ (k - 1)).map qfk.toRingHom := by
      rw [Ideal.map_pow, hΦ_K, ← Ideal.map_pow]
    rw [hp, hpow_eq] at hmem
    exact hmem
  have hmem_mk : Ideal.Quotient.mk (Ideal.span {f ^ k}) c ∈
      (I ^ (k - 1)).map (Ideal.Quotient.mk (Ideal.span {f ^ k})) := hqfk_c
  obtain ⟨d, hd, hdc⟩ := (Ideal.mem_map_iff_of_surjective
    (Ideal.Quotient.mk (Ideal.span {f ^ k})) Ideal.Quotient.mk_surjective).mp hmem_mk
  have hdiff : c - d ∈ Ideal.span {f ^ k} :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr hdc.symm)
  have hfk_mem : Ideal.span {f ^ k} ≤ I ^ (k - 1) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hfI k)
  have hcd : (c - d) + d ∈ I ^ (k - 1) := Ideal.add_mem _ (hfk_mem hdiff) hd
  simpa using hcd
end SmoothDivisor

section SmoothNormal
open MvPolynomial

/-- In a Noetherian integrally closed domain (e.g. `MvPolynomial (Fin d) ℂ`), if `z ≠ 0` and
`y ^ m ∣ z * x ^ m` for all `m ≥ 1`, then `y ∣ x`. -/
private lemma dvd_of_pow_dvd_mul_pow {D : Type*} [CommRing D] [IsDomain D] [IsNoetherianRing D]
    [IsIntegrallyClosed D] {x y z : D} (hz : z ≠ 0) (h : ∀ m : ℕ, 1 ≤ m → y ^ m ∣ z * x ^ m) :
    y ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · have h1 := h 1 le_rfl
    rw [hy, pow_one, zero_dvd_iff] at h1
    exact absurd h1 (mul_ne_zero hz (by simpa using hx))
  let K := FractionRing D
  let α : K := IsLocalization.mk' K x ⟨y, mem_nonZeroDivisors_of_ne_zero hy⟩
  let zinv : K := IsLocalization.mk' K 1 ⟨z, mem_nonZeroDivisors_of_ne_zero hz⟩
  -- Every power α^m lies in the finitely generated D-submodule D • zinv of K!
  let M : Submodule D K := Submodule.span D {zinv}
  have hM_fg : M.FG := Submodule.fg_span_singleton zinv
  have hpow_mem : ∀ m : ℕ, α ^ m ∈ M := by
    intro m
    cases m with
    | zero =>
      rw [pow_zero]
      have h1 : (1 : K) = z • zinv := by
        rw [Algebra.smul_def]
        exact ((IsLocalization.mk'_spec' K 1 ⟨z, mem_nonZeroDivisors_of_ne_zero hz⟩).trans (map_one _)).symm
      rw [h1]
      exact Submodule.smul_mem M z (Submodule.subset_span rfl)
    | succ m =>
      obtain ⟨q, hq⟩ := h (m + 1) (Nat.succ_pos m)
      have hα : α ^ (m + 1) = q • zinv := by
        rw [Algebra.smul_def]
        have hmk : α ^ (m + 1) = IsLocalization.mk' K (x ^ (m + 1))
            ⟨y ^ (m + 1), mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (m + 1) hy)⟩ := by
          rw [← IsLocalization.mk'_pow]; rfl
        rw [hmk]
        have hne : algebraMap D K (z * y ^ (m + 1)) ≠ 0 := by
          intro h0
          exact mul_ne_zero hz (pow_ne_zero (m + 1) hy) (IsFractionRing.injective D K (by simpa using h0))
        apply mul_left_cancel₀ hne
        have hL : algebraMap D K (z * y ^ (m + 1)) *
            IsLocalization.mk' K (x ^ (m + 1))
              ⟨y ^ (m + 1), mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (m + 1) hy)⟩ =
            algebraMap D K (z * x ^ (m + 1)) := by
          rw [map_mul, mul_assoc,
            IsLocalization.mk'_spec' K (x ^ (m + 1))
              ⟨y ^ (m + 1), mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (m + 1) hy)⟩,
            ← map_mul]
        have hR : algebraMap D K (z * y ^ (m + 1)) * (algebraMap D K q * zinv) =
            algebraMap D K (y ^ (m + 1) * q) := by
          have hz_spec : algebraMap D K z * zinv = 1 :=
            (IsLocalization.mk'_spec' K 1 ⟨z, mem_nonZeroDivisors_of_ne_zero hz⟩).trans (map_one _)
          calc algebraMap D K (z * y ^ (m + 1)) * (algebraMap D K q * zinv)
              = algebraMap D K (y ^ (m + 1)) * algebraMap D K q * (algebraMap D K z * zinv) := by
                  rw [map_mul]; ring
            _ = algebraMap D K (y ^ (m + 1) * q) := by rw [hz_spec, mul_one, ← map_mul]
        rw [hL, hR, hq]
      rw [hα]
      exact Submodule.smul_mem M q (Submodule.subset_span rfl)
  -- The subalgebra D[α] is contained in M, hence is a finitely generated D-module, so α is integral!
  let N : Submodule D K := Submodule.span D (Set.range (fun m : ℕ ↦ α ^ m))
  have hN_le : N ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact hpow_mem m
  have : IsNoetherian D M := isNoetherian_of_fg_of_noetherian M hM_fg
  have hN_fg : N.FG := by
    have hfg : (N.comap M.subtype).FG := IsNoetherian.noetherian (N.comap M.subtype)
    have heq : (N.comap M.subtype).map M.subtype = N := Submodule.map_comap_eq_self (by simpa using hN_le)
    rw [← heq]
    exact hfg.map M.subtype
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have h1 : (1 : K) ∈ N := Submodule.subset_span ⟨0, pow_zero α⟩
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have hN_mul : ∀ n ∈ N, α • n ∈ N := by
    intro n hn
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [smul_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [smul_comm]; exact Submodule.smul_mem _ c hu) hn
    obtain ⟨m, rfl⟩ := hu
    exact Submodule.subset_span ⟨m + 1, by dsimp only; rw [pow_succ', smul_eq_mul]⟩
  have hint : IsIntegral D α := isIntegral_of_smul_mem_submodule N hN_ne hN_fg α hN_mul
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp inferInstance hint
  refine ⟨r, ?_⟩
  have hmul := IsLocalization.eq_mk'_iff_mul_eq.mp hr
  have hmul' : algebraMap D K (r * y) = algebraMap D K x := by rw [map_mul]; exact hmul
  have heq : r * y = x := IsFractionRing.injective D K hmul'
  rw [mul_comm] at heq
  exact heq.symm

/-- If `x = a / b` is integral over a domain `A`, then there exists `c ≠ 0` in `A` such that for
every `m : ℕ`, `b ^ m ∣ c * a ^ m`. -/
private lemma exists_conductor_pow_dvd {A : Type*} [CommRing A] [IsDomain A]
    {a b : A} (hb : b ≠ 0)
    (hint : IsIntegral A (IsLocalization.mk' (FractionRing A) a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩)) :
    ∃ c : A, c ≠ 0 ∧ ∀ m : ℕ, b ^ m ∣ c * a ^ m := by
  obtain ⟨P, hPmonic, hProot⟩ := hint
  let N := P.natDegree
  refine ⟨b ^ N, pow_ne_zero N hb, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < N
    · refine ⟨b ^ (N - m) * a ^ m, ?_⟩
      calc b ^ N * a ^ m = b ^ (m + (N - m)) * a ^ m := by rw [Nat.add_sub_of_le (by omega)]
        _ = b ^ m * (b ^ (N - m) * a ^ m) := by rw [pow_add]; ring
    · have hpoly : a ^ N = - ∑ i ∈ Finset.range N, P.coeff i * a ^ i * b ^ (N - i) := by
        have h0 : Polynomial.aeval (IsLocalization.mk' (FractionRing A) a
            ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩) P = 0 := hProot
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hPmonic.coeff_natDegree,
          one_smul] at h0
        have hb_mul : ∀ i ≤ N,
            algebraMap A (FractionRing A) (b ^ N) *
              (IsLocalization.mk' (FractionRing A) a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩) ^ i =
            algebraMap A (FractionRing A) (a ^ i * b ^ (N - i)) := by
          intro i hi
          have hpow_mk : (IsLocalization.mk' (FractionRing A) a
              ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩) ^ i =
              IsLocalization.mk' (FractionRing A) (a ^ i)
                ⟨b ^ i, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero i hb)⟩ := by
            rw [← IsLocalization.mk'_pow]; rfl
          rw [hpow_mk]
          have hmk : algebraMap A (FractionRing A) (b ^ i) *
              IsLocalization.mk' (FractionRing A) (a ^ i)
                ⟨b ^ i, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero i hb)⟩ =
              algebraMap A (FractionRing A) (a ^ i) :=
            IsLocalization.mk'_spec' (FractionRing A) (a ^ i)
              ⟨b ^ i, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero i hb)⟩
          have hsplit : b ^ N = b ^ (N - i) * b ^ i := by
            rw [← pow_add, Nat.sub_add_cancel hi]
          calc algebraMap A (FractionRing A) (b ^ N) *
                IsLocalization.mk' (FractionRing A) (a ^ i)
                  ⟨b ^ i, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero i hb)⟩
              = algebraMap A (FractionRing A) (b ^ (N - i)) *
                (algebraMap A (FractionRing A) (b ^ i) *
                  IsLocalization.mk' (FractionRing A) (a ^ i)
                    ⟨b ^ i, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero i hb)⟩) := by
                  rw [hsplit, map_mul, mul_assoc]
            _ = algebraMap A (FractionRing A) (b ^ (N - i)) *
                algebraMap A (FractionRing A) (a ^ i) := by rw [hmk]
            _ = algebraMap A (FractionRing A) (a ^ i * b ^ (N - i)) := by rw [← map_mul, mul_comm]
        have hclear : algebraMap A (FractionRing A)
            (a ^ N + ∑ i ∈ Finset.range N, P.coeff i * a ^ i * b ^ (N - i)) = 0 := by
          have hmul0 := congrArg (algebraMap A (FractionRing A) (b ^ N) * ·) h0
          rw [mul_zero, mul_add, Finset.mul_sum] at hmul0
          rw [← hmul0, map_add, map_sum, add_comm]
          congr 1
          · apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mem_range] at hi
            calc algebraMap A (FractionRing A) (P.coeff i * a ^ i * b ^ (N - i))
                = algebraMap A (FractionRing A) (P.coeff i) *
                  algebraMap A (FractionRing A) (a ^ i * b ^ (N - i)) := by rw [← map_mul, mul_assoc]
              _ = algebraMap A (FractionRing A) (P.coeff i) *
                  (algebraMap A (FractionRing A) (b ^ N) *
                    IsLocalization.mk' (FractionRing A) a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩ ^ i) := by
                    rw [hb_mul i (by omega)]
              _ = algebraMap A (FractionRing A) (b ^ N) *
                  P.coeff i • IsLocalization.mk' (FractionRing A) a ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩ ^ i := by
                    rw [Algebra.smul_def]; ring
          · simpa using (hb_mul N le_rfl).symm
        have hzero : a ^ N + ∑ i ∈ Finset.range N, P.coeff i * a ^ i * b ^ (N - i) = 0 :=
          IsFractionRing.injective A (FractionRing A) (by simpa using hclear)
        exact eq_neg_of_add_eq_zero_left hzero
      have hdecomp : b ^ N * a ^ m =
          - ∑ i ∈ Finset.range N, P.coeff i * b ^ (N - i) * (b ^ N * a ^ (m - N + i)) := by
        have hmN : a ^ m = a ^ (m - N) * a ^ N := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hmN, hpoly, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add]
        ring
      rw [hdecomp]
      apply dvd_neg.mpr
      apply Finset.dvd_sum
      intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨q, hq⟩ := ih (m - N + i) (by omega)
      refine ⟨P.coeff i * q, ?_⟩
      rw [hq]
      have hpow : b ^ m = b ^ (N - i) * b ^ (m - N + i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      ring

/-- Any Noetherian local domain `A` that is formally smooth over `ℂ` with residue field `ℂ`
is integrally closed. -/
private lemma local_smooth_isIntegrallyClosed
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra ℂ A] [Algebra.FormallySmooth ℂ A]
    (hbij_A : Function.Bijective (algebraMap ℂ (A ⧸ IsLocalRing.maximalIdeal A))) :
    IsIntegrallyClosed A := by
  let 𝔪 : Ideal A := IsLocalRing.maximalIdeal A
  let resEquiv : ℂ ≃ₐ[ℂ] (A ⧸ 𝔪) := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ 𝔪)) hbij_A
  let res : A →ₐ[ℂ] ℂ := resEquiv.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ 𝔪)
  have hres_ker : ∀ a : A, res a = 0 ↔ a ∈ 𝔪 := by
    intro a
    change resEquiv.symm (Ideal.Quotient.mk 𝔪 a) = 0 ↔ a ∈ 𝔪
    rw [map_eq_zero_iff _ resEquiv.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hres_sub : ∀ a : A, a - algebraMap ℂ A (res a) ∈ 𝔪 := by
    intro a
    rw [← hres_ker, map_sub, AlgHom.commutes]
    exact sub_self _
  -- Step 2 - Finite ℂ-basis of 𝔪 / 𝔪^2, lifted to generators t  - Fin d → A of 𝔪.
  let Q := ↥𝔪 ⧸ (𝔪 • (⊤ : Submodule A ↥𝔪))
  have : Module.Finite A ↥𝔪 := inferInstance
  have : Module.Finite A Q := Module.Finite.quotient A _
  have hQ_fin : Module.Finite ℂ Q := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := Q)
    refine Module.finite_def.mpr ⟨S, ?_⟩
    rw [eq_top_iff]
    intro q _
    have hqA : q ∈ Submodule.span A (S : Set Q) := hS.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx)
      (Submodule.zero_mem _) (fun x y _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun a x _ hx ↦ ?_) hqA
    have hsmul : a • x = (res a) • x := by
      have hdiff : (a - algebraMap ℂ A (res a)) • x = 0 := by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul (hres_sub a) Submodule.mem_top
      rw [sub_smul, algebraMap_smul] at hdiff
      exact sub_eq_zero.mp hdiff
    rw [hsmul]
    exact Submodule.smul_mem _ _ hx
  let d := Module.finrank ℂ Q
  let b : Module.Basis (Fin d) ℂ Q := Module.finBasis ℂ Q
  choose t_sub ht_sub using fun i : Fin d ↦ Submodule.Quotient.mk_surjective _ (b i)
  let t : Fin d → A := fun i ↦ (t_sub i).1
  have ht_mem : ∀ i, t i ∈ 𝔪 := fun i ↦ (t_sub i).2
  have ht_span : Ideal.span (Set.range t) = 𝔪 := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact ht_mem i
    · have hle_sup : 𝔪 ≤ Ideal.span (Set.range t) ⊔ 𝔪 * 𝔪 := by
        intro a ha
        let q : Q := Submodule.Quotient.mk ⟨a, ha⟩
        have hq : q = ∑ i : Fin d, (b.repr q i) • b i := (b.sum_repr q).symm
        let a' : A := ∑ i : Fin d, algebraMap ℂ A (b.repr q i) * t i
        have ha'_mem : a' ∈ Ideal.span (Set.range t) := by
          apply Ideal.sum_mem
          intro i _
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        have ha'_m : a' ∈ 𝔪 := by
          apply Ideal.sum_mem
          intro i _
          exact Ideal.mul_mem_left _ _ (ht_mem i)
        have hsub_zero : (Submodule.Quotient.mk ⟨a - a', Ideal.sub_mem _ ha ha'_m⟩ : Q) = 0 := by
          have heq : (⟨a - a', Ideal.sub_mem _ ha ha'_m⟩ : ↥𝔪) =
              ⟨a, ha⟩ - ∑ i : Fin d, (b.repr q i) • t_sub i := by
            apply Subtype.ext
            simp only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, a', t]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            exact (Algebra.smul_def (b.repr q i) (t_sub i).1).symm
          rw [heq, Submodule.Quotient.mk_sub]
          have hsum_eq : (Submodule.Quotient.mk (∑ i : Fin d, (b.repr q i) • t_sub i) : Q) = q := by
            change (Submodule.mkQ (𝔪 • (⊤ : Submodule A ↥𝔪))) (∑ i : Fin d, (b.repr q i) • t_sub i) = q
            rw [map_sum]
            refine Eq.trans ?_ hq.symm
            apply Finset.sum_congr rfl
            intro i _
            rw [← ht_sub i]
            change Submodule.Quotient.mk ((b.repr q i) • t_sub i) =
              (b.repr q i) • Submodule.Quotient.mk (t_sub i)
            rw [← algebraMap_smul A (b.repr q i), Submodule.Quotient.mk_smul, algebraMap_smul]
          rw [hsum_eq]
          exact sub_self q
        rw [Submodule.Quotient.mk_eq_zero] at hsub_zero
        have hdiff_m2 : ∀ u : ↥𝔪, u ∈ 𝔪 • (⊤ : Submodule A ↥𝔪) → u.1 ∈ 𝔪 * 𝔪 := by
          intro u hu
          refine Submodule.smul_induction_on hu ?_ ?_
          · intro r hr x _
            exact Ideal.mul_mem_mul hr x.2
          · intro x y hx hy
            exact Ideal.add_mem _ hx hy
        have hsum : a = a' + (a - a') := by ring
        rw [hsum]
        exact Ideal.add_mem _ (Ideal.mem_sup_left ha'_mem)
          (Ideal.mem_sup_right (hdiff_m2 _ hsub_zero))
      let I0 := Ideal.span (Set.range t)
      have h1 : 𝔪 ≤ I0 ⊔ 𝔪 • 𝔪 := by simpa [smul_eq_mul] using hle_sup
      have hle_jac : 𝔪 ≤ Ideal.jacobson ⊥ := by
        rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian 𝔪) hle_jac h1
  -- Step 3 - Build g  - A →ₐ[ℂ] MvPolynomial (Fin d) ℂ ⧸ Xideal^2 with g (t i) = mk (X i).
  let Xideal : Ideal (MvPolynomial (Fin d) ℂ) := Ideal.span (Set.range MvPolynomial.X)
  let q2 : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ ⧸ Xideal ^ 2 :=
    Ideal.Quotient.mkₐ ℂ (Xideal ^ 2)
  let coord : A → Fin d → ℂ := fun a i ↦
    b.repr (Submodule.Quotient.mk ⟨a - algebraMap ℂ A (res a), hres_sub a⟩) i
  have hcoord_m2 : ∀ a ∈ 𝔪 * 𝔪, ∀ i, coord a i = 0 := by
    intro a ha i
    have hresa : res a = 0 := (hres_ker a).mpr (Ideal.mul_le_left ha)
    have hsub_gen : ∀ u ∈ 𝔪 * 𝔪, ∃ hu : u ∈ 𝔪, (⟨u, hu⟩ : ↥𝔪) ∈ 𝔪 • (⊤ : Submodule A ↥𝔪) := by
      intro u hu
      refine Submodule.mul_induction_on hu (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
      · exact ⟨Ideal.mul_le_left (Ideal.mul_mem_mul hx hy), by
          have : (⟨x * y, Ideal.mul_le_left (Ideal.mul_mem_mul hx hy)⟩ : ↥𝔪) = x • ⟨y, hy⟩ := rfl
          rw [this]
          exact Submodule.smul_mem_smul hx Submodule.mem_top⟩
      · obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hy1, hy2⟩ := hy
        exact ⟨Ideal.add_mem _ hx1 hy1, Submodule.add_mem _ hx2 hy2⟩
    have hsub : (⟨a - algebraMap ℂ A (res a), hres_sub a⟩ : ↥𝔪) ∈ 𝔪 • (⊤ : Submodule A ↥𝔪) := by
      obtain ⟨ha1, ha2⟩ := hsub_gen a ha
      have heq : (⟨a - algebraMap ℂ A (res a), hres_sub a⟩ : ↥𝔪) = ⟨a, ha1⟩ := by
        apply Subtype.ext; simp [hresa]
      rw [heq]
      exact ha2
    have hq0 : (Submodule.Quotient.mk ⟨a - algebraMap ℂ A (res a), hres_sub a⟩ : Q) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hsub
    simp [coord, hq0]
  have hcoord_t : ∀ i j : Fin d, coord (t i) j = if i = j then 1 else 0 := by
    intro i j
    have hrest : res (t i) = 0 := (hres_ker (t i)).mpr (ht_mem i)
    have hmk : (Submodule.Quotient.mk ⟨t i - algebraMap ℂ A (res (t i)), hres_sub (t i)⟩ : Q) =
        b i := by
      rw [← ht_sub i]
      congr 1
      apply Subtype.ext
      simp [hrest, t]
    simp only [coord, hmk, b.repr_self, Finsupp.single_apply]
  have hcoord_add : ∀ x y : A, ∀ i, coord (x + y) i = coord x i + coord y i := by
    intro x y i
    have heq : (⟨(x + y) - algebraMap ℂ A (res (x + y)), hres_sub (x + y)⟩ : ↥𝔪) =
        ⟨x - algebraMap ℂ A (res x), hres_sub x⟩ + ⟨y - algebraMap ℂ A (res y), hres_sub y⟩ := by
      apply Subtype.ext; change (x + y) - algebraMap ℂ A (res (x + y)) =
        (x - algebraMap ℂ A (res x)) + (y - algebraMap ℂ A (res y))
      rw [map_add, map_add]; ring
    change b.repr (Submodule.Quotient.mk _) i = _
    rw [heq, Submodule.Quotient.mk_add, map_add, Finsupp.add_apply]
  have hcoord_mul : ∀ x y : A, ∀ i,
      coord (x * y) i = res x * coord y i + res y * coord x i := by
    intro x y i
    have hprod_m2 : (x - algebraMap ℂ A (res x)) * (y - algebraMap ℂ A (res y)) ∈ 𝔪 * 𝔪 :=
      Ideal.mul_mem_mul (hres_sub x) (hres_sub y)
    have hident : x * y - algebraMap ℂ A (res (x * y)) =
        algebraMap ℂ A (res x) * (y - algebraMap ℂ A (res y)) +
        algebraMap ℂ A (res y) * (x - algebraMap ℂ A (res x)) +
        (x - algebraMap ℂ A (res x)) * (y - algebraMap ℂ A (res y)) := by
      rw [map_mul, map_mul]; ring
    have h1 : coord ((x - algebraMap ℂ A (res x)) * (y - algebraMap ℂ A (res y))) i = 0 :=
      hcoord_m2 _ hprod_m2 i
    have hres_smul : ∀ (c : ℂ) (u : A) (hu : u ∈ 𝔪),
        coord (algebraMap ℂ A c * u) i = c * coord u i := by
      intro c u hu
      have hru : res u = 0 := (hres_ker u).mpr hu
      have hrcu : res (algebraMap ℂ A c * u) = 0 := by rw [map_mul, hru, mul_zero]
      have heq : (⟨algebraMap ℂ A c * u - algebraMap ℂ A (res (algebraMap ℂ A c * u)),
          hres_sub _⟩ : ↥𝔪) = c • ⟨u - algebraMap ℂ A (res u), hres_sub u⟩ := by
        apply Subtype.ext
        change algebraMap ℂ A c * u - algebraMap ℂ A (res (algebraMap ℂ A c * u)) =
          c • (u - algebraMap ℂ A (res u))
        rw [hru, hrcu, map_zero, sub_zero, sub_zero, Algebra.smul_def]
      change b.repr (Submodule.Quotient.mk _) i = _
      rw [heq, Submodule.Quotient.mk_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hres_zero : ∀ u ∈ 𝔪, res u = 0 := fun u hu ↦ (hres_ker u).mpr hu
    have hcoord_sub : coord (x * y) i = coord (x * y - algebraMap ℂ A (res (x * y))) i := by
      have hsub_r : res (x * y - algebraMap ℂ A (res (x * y))) = 0 :=
        hres_zero _ (hres_sub (x * y))
      simp only [coord, hsub_r, map_zero, sub_zero]
    rw [hcoord_sub, hident, hcoord_add, hcoord_add, h1, add_zero,
      hres_smul _ _ (hres_sub y), hres_smul _ _ (hres_sub x)]
    have hcy : coord (y - algebraMap ℂ A (res y)) i = coord y i := by
      simp only [coord, hres_zero _ (hres_sub y), map_zero, sub_zero]
    have hcx : coord (x - algebraMap ℂ A (res x)) i = coord x i := by
      simp only [coord, hres_zero _ (hres_sub x), map_zero, sub_zero]
    rw [hcy, hcx]
  have hcoord_zero_of_eq : ∀ a : A, a = algebraMap ℂ A (res a) → ∀ i, coord a i = 0 := by
    intro a ha i
    have h0 : (⟨a - algebraMap ℂ A (res a), hres_sub a⟩ : ↥𝔪) = 0 := by
      apply Subtype.ext; exact sub_eq_zero.mpr ha
    change b.repr (Submodule.Quotient.mk _) i = 0
    rw [h0, Submodule.Quotient.mk_zero, map_zero, Finsupp.zero_apply]
  let g : A →ₐ[ℂ] MvPolynomial (Fin d) ℂ ⧸ Xideal ^ 2 :=
    { toFun := fun a ↦ q2 (C (res a) + ∑ i : Fin d, C (coord a i) * X i)
      map_one' := by
        have h1 : ∀ i, coord 1 i = 0 := hcoord_zero_of_eq 1 (by simp)
        simp [h1]
      map_mul' := fun x y ↦ by
        rw [← map_mul]
        apply Ideal.Quotient.eq.mpr
        have hdiff : (C (res (x * y)) + ∑ i : Fin d, C (coord (x * y) i) * X i) -
            (C (res x) + ∑ i : Fin d, C (coord x i) * X i) *
            (C (res y) + ∑ i : Fin d, C (coord y i) * X i) =
            - ((∑ i : Fin d, C (coord x i) * X i) * (∑ j : Fin d, C (coord y j) * X j)) := by
          have hlin : ∑ i : Fin d, C (coord (x * y) i) * X i =
              C (res x) * (∑ i : Fin d, C (coord y i) * X i) +
              C (res y) * (∑ i : Fin d, C (coord x i) * X i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [hcoord_mul, map_add, map_mul, map_mul]
            ring
          rw [map_mul, map_mul, hlin]
          ring
        rw [hdiff]
        apply Submodule.neg_mem
        rw [pow_two]
        apply Ideal.mul_mem_mul
        · apply Ideal.sum_mem; intro i _
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        · apply Ideal.sum_mem; intro j _
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
      map_zero' := by
        have h0 : ∀ i, coord 0 i = 0 := hcoord_zero_of_eq 0 (by simp)
        simp [h0]
      map_add' := fun x y ↦ by
        rw [← map_add]
        congr 1
        simp only [map_add, hcoord_add, add_mul, Finset.sum_add_distrib]
        ring
      commutes' := fun c ↦ by
        have hc : ∀ i, coord (algebraMap ℂ A c) i = 0 := hcoord_zero_of_eq _ (by simp)
        simp [hc] }
  have hg_t : ∀ i : Fin d, g (t i) = q2 (X i) := by
    intro i
    have hrest : res (t i) = 0 := (hres_ker (t i)).mpr (ht_mem i)
    change q2 (C (res (t i)) + ∑ j : Fin d, C (coord (t i) j) * X j) = q2 (X i)
    simp [hrest, hcoord_t]
  -- Step 4 - For every k ≥ 2, lift g to φ_k  - A →ₐ[ℂ] MvPolynomial (Fin d) ℂ ⧸ Xideal ^ k!
  have hex_lift : ∀ k : ℕ, 2 ≤ k →
      ∃ φ : A →ₐ[ℂ] MvPolynomial (Fin d) ℂ ⧸ Xideal ^ k,
        (∀ i : Fin d, ∃ r ∈ Xideal ^ 2, φ (t i) = Ideal.Quotient.mk (Xideal ^ k) (X i + r)) ∧
        (∀ a ∈ 𝔪, φ a ∈ Xideal.map (Ideal.Quotient.mk (Xideal ^ k))) := by
    intro k hk
    let qk : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ ⧸ Xideal ^ k :=
      Ideal.Quotient.mkₐ ℂ (Xideal ^ k)
    let J : Ideal (MvPolynomial (Fin d) ℂ ⧸ Xideal ^ k) := (Xideal ^ 2).map qk.toRingHom
    have hJnil : IsNilpotent J := by
      refine ⟨k, ?_⟩
      rw [Ideal.zero_eq_bot, ← Ideal.map_pow, ← pow_mul, Ideal.map_eq_bot_iff_le_ker]
      intro p hp
      change qk p = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_pow_right (by omega) hp)
    have hle : Xideal ^ k ≤ Xideal ^ 2 := Ideal.pow_le_pow_right hk
    let liftQ2 : MvPolynomial (Fin d) ℂ ⧸ Xideal ^ k →ₐ[ℂ] MvPolynomial (Fin d) ℂ ⧸ Xideal ^ 2 :=
      Ideal.Quotient.liftₐ (Xideal ^ k) q2 fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hle hp)
    let toQ2 : (MvPolynomial (Fin d) ℂ ⧸ Xideal ^ k) ⧸ J →ₐ[ℂ]
        MvPolynomial (Fin d) ℂ ⧸ Xideal ^ 2 :=
      Ideal.Quotient.liftₐ J liftQ2 fun y hy ↦ by
        obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective qk.toRingHom
          Ideal.Quotient.mk_surjective).mp hy
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    let fromQ2 : MvPolynomial (Fin d) ℂ ⧸ Xideal ^ 2 →ₐ[ℂ]
        (MvPolynomial (Fin d) ℂ ⧸ Xideal ^ k) ⧸ J :=
      Ideal.Quotient.liftₐ (Xideal ^ 2) ((Ideal.Quotient.mkₐ ℂ J).comp qk) fun p hp ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem qk.toRingHom hp)
    obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_lift J hJnil (fromQ2.comp g)
    have hφ_proj : ∀ a : A, liftQ2 (φ a) = g a := by
      intro a
      have h1 := AlgHom.congr_fun hφ a
      have h2 := congrArg toQ2 h1
      have hto_from : ∀ z, toQ2 (fromQ2 z) = z := by
        intro z; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl
      exact h2.trans (hto_from (g a))
    refine ⟨φ, fun i ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (φ (t i))
      have h2 := hφ_proj (t i)
      rw [← hp, hg_t i] at h2
      have hmem : p - X i ∈ Xideal ^ 2 :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr h2)
      refine ⟨p - X i, hmem, ?_⟩
      rw [← hp, add_sub_cancel]
    · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (φ a)
      have h2 := hφ_proj a
      rw [← hp] at h2
      have hga : g a ∈ Xideal.map q2.toRingHom := by
        have hresa : res a = 0 := (hres_ker a).mpr ha
        change q2 (C (res a) + ∑ i : Fin d, C (coord a i) * X i) ∈ Xideal.map q2.toRingHom
        rw [hresa, map_zero, zero_add]
        apply Ideal.mem_map_of_mem q2.toRingHom
        apply Ideal.sum_mem; intro i _
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      obtain ⟨u, hu, hu_eq⟩ := (Ideal.mem_map_iff_of_surjective q2.toRingHom
        Ideal.Quotient.mk_surjective).mp (h2.symm ▸ hga)
      have hdiff : p - u ∈ Xideal ^ 2 :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr hu_eq.symm)
      have hp_mem : p ∈ Xideal := by
        have h1 : p - u ∈ Xideal := Ideal.pow_le_self (by omega) hdiff
        simpa using Ideal.add_mem _ h1 hu
      rw [← hp]
      exact Ideal.mem_map_of_mem _ hp_mem
  -- Step 5 - Initial form theorem!
  have hhom_Xideal : ∀ (n : ℕ) (p : MvPolynomial (Fin d) ℂ),
      p.IsHomogeneous n → p ∈ Xideal ^ (n + 1) → p = 0 := by
    intro n p hp hmem
    have hcoeff0 : ∀ q ∈ Xideal ^ (n + 1), ∀ s : Fin d →₀ ℕ, s.sum (fun _ e ↦ e) = n →
        q.coeff s = 0 := by
      intro q hq
      have hgen : ∀ m : ℕ, ∀ q ∈ Xideal ^ m, ∀ s : Fin d →₀ ℕ, s.sum (fun _ e ↦ e) < m →
          q.coeff s = 0 := by
        intro m
        induction m with
        | zero => intro _ _ _ hs; omega
        | succ m ih =>
          intro q hq
          rw [pow_succ] at hq
          refine Submodule.mul_induction_on hq (fun u hu v hv s hs ↦ ?_)
            (fun u v hu hv s hs ↦ by rw [coeff_add, hu s hs, hv s hs, add_zero])
          have hv0 : v.coeff 0 = 0 := by
            have heval : MvPolynomial.eval (0 : Fin d → ℂ) v = 0 := by
              have hle : Xideal ≤ RingHom.ker (MvPolynomial.eval (0 : Fin d → ℂ)) := by
                rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp
              exact hle hv
            rw [eval_zero, constantCoeff_eq] at heval
            exact heval
          rw [coeff_mul]
          apply Finset.sum_eq_zero
          intro x hx
          have hx' : x.1 + x.2 = s := by simpa using hx
          by_cases hx2 : x.2 = 0
          · rw [hx2, hv0, mul_zero]
          · have hpos : 0 < x.2.sum (fun _ e ↦ e) := by
              obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hx2
              exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
            have hsum_eq : x.1.sum (fun _ e ↦ e) + x.2.sum (fun _ e ↦ e) =
                s.sum (fun _ e ↦ e) := by
              rw [← hx', Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
            rw [ih u hu x.1 (by omega), zero_mul]
      intro s hs
      exact hgen (n + 1) q hq s (by omega)
    ext s
    rw [coeff_zero]
    by_cases hdeg : s.sum (fun _ e ↦ e) = n
    · exact hcoeff0 p hmem s hdeg
    · exact hp.coeff_eq_zero hdeg
  have hex_hom : ∀ (n : ℕ) (a : A), a ∈ 𝔪 ^ n →
      ∃ p : MvPolynomial (Fin d) ℂ, p.IsHomogeneous n ∧ a - MvPolynomial.aeval t p ∈ 𝔪 ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro a _
      refine ⟨C (res a), isHomogeneous_C _ _, ?_⟩
      simpa using hres_sub a
    | succ n ih =>
      intro a ha
      rw [pow_succ, ← ht_span] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro u hu v hv
        rw [ht_span] at hu
        obtain ⟨p, hp_hom, hp_sub⟩ := ih u hu
        obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hv
        let q : MvPolynomial (Fin d) ℂ := ∑ i : Fin d, C (res (c i)) * X i
        have hq_hom : q.IsHomogeneous 1 := by
          apply IsHomogeneous.sum
          intro i _
          simpa using (isHomogeneous_C (Fin d) (res (c i))).mul (isHomogeneous_X ℂ i)
        have hq_sub : v - MvPolynomial.aeval t q ∈ 𝔪 ^ 2 := by
          rw [← hc, map_sum]
          have hdiff : (∑ i : Fin d, c i * t i) - ∑ i : Fin d, MvPolynomial.aeval t (C (res (c i)) * X i) =
              ∑ i : Fin d, (c i - algebraMap ℂ A (res (c i))) * t i := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            simp [sub_mul]
          rw [hdiff, pow_two]
          apply Ideal.sum_mem
          intro i _
          exact Ideal.mul_mem_mul (hres_sub (c i)) (ht_mem i)
        refine ⟨p * q, hp_hom.mul hq_hom, ?_⟩
        rw [map_mul]
        have hident : u * v - MvPolynomial.aeval t p * MvPolynomial.aeval t q =
            (u - MvPolynomial.aeval t p) * v + MvPolynomial.aeval t p * (v - MvPolynomial.aeval t q) := by
          ring
        rw [hident]
        apply Ideal.add_mem
        · have hv_m : v ∈ 𝔪 := ht_span ▸ hv
          rw [pow_succ]
          exact Ideal.mul_mem_mul hp_sub hv_m
        · have haeval_p : MvPolynomial.aeval t p ∈ 𝔪 ^ n := by
            have h1 : MvPolynomial.aeval t p = u - (u - MvPolynomial.aeval t p) := by ring
            rw [h1]
            exact Ideal.sub_mem _ hu (Ideal.pow_le_pow_right (by omega) hp_sub)
          have hpow : 𝔪 ^ (n + 2) = 𝔪 ^ n * 𝔪 ^ 2 := by rw [pow_add]
          rw [hpow]
          exact Ideal.mul_mem_mul haeval_p hq_sub
      · intro x y hx hy
        obtain ⟨px, hpx_hom, hpx_sub⟩ := hx
        obtain ⟨py, hpy_hom, hpy_sub⟩ := hy
        refine ⟨px + py, hpx_hom.add hpy_hom, ?_⟩
        rw [map_add]
        have : x + y - (MvPolynomial.aeval t px + MvPolynomial.aeval t py) =
            (x - MvPolynomial.aeval t px) + (y - MvPolynomial.aeval t py) := by ring
        rw [this]
        exact Ideal.add_mem _ hpx_sub hpy_sub
  have haeval_inj : ∀ (n : ℕ) (p : MvPolynomial (Fin d) ℂ),
      p.IsHomogeneous n → MvPolynomial.aeval t p ∈ 𝔪 ^ (n + 1) → p = 0 := by
    intro n p hp hmem
    obtain ⟨φ, hφ_t, hφ_m⟩ := hex_lift (max 2 (n + 1)) (le_max_left _ _)
    let k := max 2 (n + 1)
    let qk := Ideal.Quotient.mk (Xideal ^ k)
    have hφ_pow : ∀ m : ℕ, ∀ a ∈ 𝔪 ^ m, φ a ∈ (Xideal ^ m).map qk := by
      intro m
      induction m with
      | zero => intro a _; simp [Ideal.map_top]
      | succ m ih =>
        intro a ha
        rw [pow_succ] at ha ⊢
        refine Submodule.mul_induction_on ha (fun u hu v hv ↦ ?_)
          (fun u v hu hv ↦ by rw [map_add]; exact Ideal.add_mem _ hu hv)
        rw [map_mul, Ideal.map_mul]
        exact Ideal.mul_mem_mul (ih u hu) (hφ_m v hv)
    have hφ_aeval : φ (MvPolynomial.aeval t p) - qk p ∈ (Xideal ^ (n + 1)).map qk := by
      have hX_diff : ∀ i : Fin d, φ (t i) - qk (X i) ∈ (Xideal ^ 2).map qk := by
        intro i
        obtain ⟨r, hr, hreq⟩ := hφ_t i
        have hsub : φ (t i) - qk (X i) = qk r := by
          rw [hreq, map_add, add_sub_cancel_left]
        rw [hsub]
        exact Ideal.mem_map_of_mem qk hr
      have hX_mem : ∀ i : Fin d, φ (t i) ∈ Xideal.map qk := fun i ↦ hφ_m (t i) (ht_mem i)
      have hmon : ∀ (s : Fin d →₀ ℕ),
          φ (MvPolynomial.aeval t (monomial s (1 : ℂ))) - qk (monomial s 1) ∈
            (Xideal ^ (s.sum (fun _ e ↦ e) + 1)).map qk := by
        intro s
        induction s using Finsupp.induction_linear with
        | zero => simp
        | add s1 s2 ih1 ih2 =>
          have hmul : monomial (s1 + s2) (1 : ℂ) = monomial s1 1 * monomial s2 1 := by
            rw [monomial_mul, mul_one]
          rw [hmul, map_mul, map_mul, map_mul]
          have hsum_deg : (s1 + s2).sum (fun _ e ↦ e) =
              s1.sum (fun _ e ↦ e) + s2.sum (fun _ e ↦ e) :=
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
          rw [hsum_deg]
          have hident : ∀ (a1 a2 b1 b2 : MvPolynomial (Fin d) ℂ ⧸ Xideal ^ k),
              a1 * a2 - b1 * b2 = (a1 - b1) * a2 + b1 * (a2 - b2) := fun _ _ _ _ ↦ by ring
          rw [hident]
          have hmon_mem : ∀ (u : Fin d →₀ ℕ), monomial u (1 : ℂ) ∈ Xideal ^ (u.sum (fun _ e ↦ e)) := by
            intro u
            induction u using Finsupp.induction_linear with
            | zero => simp
            | add u1 u2 hu1 hu2 =>
              rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), pow_add]
              have : monomial (u1 + u2) (1 : ℂ) = monomial u1 1 * monomial u2 1 := by
                rw [monomial_mul, mul_one]
              rw [this]
              exact Ideal.mul_mem_mul hu1 hu2
            | single i e =>
              rw [Finsupp.sum_single_index rfl]
              have : monomial (Finsupp.single i e) (1 : ℂ) = (X i) ^ e := by
                rw [X_pow_eq_monomial]
              rw [this]
              have hXi : (X i : MvPolynomial (Fin d) ℂ) ∈ Xideal :=
                Ideal.subset_span (Set.mem_range_self i)
              exact Ideal.pow_mem_pow hXi e
          have hmon_phi : ∀ (u : Fin d →₀ ℕ),
              φ (MvPolynomial.aeval t (monomial u (1 : ℂ))) ∈ (Xideal ^ (u.sum (fun _ e ↦ e))).map qk := by
            intro u
            have hau : MvPolynomial.aeval t (monomial u (1 : ℂ)) ∈ 𝔪 ^ (u.sum (fun _ e ↦ e)) := by
              rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.sum]
              have hprod : ∀ S : Finset (Fin d), ∏ a ∈ S, t a ^ u a ∈ 𝔪 ^ ∑ a ∈ S, u a := by
                intro S
                induction S using Finset.induction_on with
                | empty => simp
                | insert i S hi ihS =>
                  rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
                  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ht_mem i) (u i)) ihS
              exact hprod u.support
            exact hφ_pow _ _ hau
          apply Ideal.add_mem
          · have h1 := Ideal.mul_mem_mul ih1 (hmon_phi s2)
            rw [← Ideal.map_mul, ← pow_add] at h1
            have hdeg_eq : s1.sum (fun _ e ↦ e) + 1 + s2.sum (fun _ e ↦ e) =
                s1.sum (fun _ e ↦ e) + s2.sum (fun _ e ↦ e) + 1 := by omega
            rwa [hdeg_eq] at h1
          · have h2 := Ideal.mul_mem_mul (Ideal.mem_map_of_mem qk (hmon_mem s1)) ih2
            rw [← Ideal.map_mul, ← pow_add] at h2
            have hdeg_eq : s1.sum (fun _ e ↦ e) + (s2.sum (fun _ e ↦ e) + 1) =
                s1.sum (fun _ e ↦ e) + s2.sum (fun _ e ↦ e) + 1 := by omega
            rwa [hdeg_eq] at h2
        | single i e =>
          rw [Finsupp.sum_single_index rfl]
          have : monomial (Finsupp.single i e) (1 : ℂ) = (X i) ^ e := X_pow_eq_monomial.symm
          rw [this, map_pow, map_pow, map_pow, aeval_X]
          clear this
          induction e with
          | zero => simp
          | succ e ihe =>
            have hident : φ (t i) ^ (e + 1) - qk (X i) ^ (e + 1) =
                (φ (t i) ^ e - qk (X i) ^ e) * φ (t i) + qk (X i) ^ e * (φ (t i) - qk (X i)) := by
              rw [pow_succ, pow_succ]; ring
            rw [hident]
            apply Ideal.add_mem
            · have h1 := Ideal.mul_mem_mul ihe (hX_mem i)
              rw [← Ideal.map_mul, ← pow_succ] at h1
              exact h1
            · have hqXe : qk (X i) ^ e ∈ (Xideal ^ e).map qk := by
                rw [← map_pow]
                have hXi : (X i : MvPolynomial (Fin d) ℂ) ∈ Xideal :=
                  Ideal.subset_span (Set.mem_range_self i)
                exact Ideal.mem_map_of_mem qk (Ideal.pow_mem_pow hXi e)
              have h2 := Ideal.mul_mem_mul hqXe (hX_diff i)
              rw [← Ideal.map_mul, ← pow_add] at h2
              exact h2
      rw [p.as_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro s hs
      have hdeg : s.sum (fun _ e ↦ e) = n := by
        have hne : p.coeff s ≠ 0 := Finsupp.mem_support_iff.mp hs
        by_contra hne_deg
        exact hne (hp.coeff_eq_zero hne_deg)
      have hmon_eq : monomial s (p.coeff s) = C (p.coeff s) * monomial s 1 := by
        rw [C_mul_monomial, mul_one]
      rw [hmon_eq, map_mul, map_mul, map_mul, aeval_C, AlgHom.commutes]
      have hC_eq : algebraMap ℂ (MvPolynomial (Fin d) ℂ ⧸ Xideal ^ k) (p.coeff s) =
          qk (C (p.coeff s)) := rfl
      rw [hC_eq, ← mul_sub]
      apply Ideal.mul_mem_left
      have hms := hmon s
      rw [hdeg] at hms
      exact hms
    have hφ_zero : φ (MvPolynomial.aeval t p) ∈ (Xideal ^ (n + 1)).map qk :=
      hφ_pow (n + 1) _ hmem
    have hqkp : qk p ∈ (Xideal ^ (n + 1)).map qk := by
      have hsub := Ideal.sub_mem _ hφ_zero hφ_aeval
      have heq : φ (MvPolynomial.aeval t p) - (φ (MvPolynomial.aeval t p) - qk p) = qk p := by ring
      rwa [heq] at hsub
    obtain ⟨u, hu, hu_eq⟩ := (Ideal.mem_map_iff_of_surjective qk Ideal.Quotient.mk_surjective).mp hqkp
    have hdiff : p - u ∈ Xideal ^ k :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr hu_eq.symm)
    have hp_mem : p ∈ Xideal ^ (n + 1) := by
      have h1 : p - u ∈ Xideal ^ (n + 1) := Ideal.pow_le_pow_right (le_max_right _ _) hdiff
      have hadd := Ideal.add_mem _ h1 hu
      have heq : p - u + u = p := sub_add_cancel p u
      rwa [heq] at hadd
    exact hhom_Xideal n p hp hp_mem
  -- Step 6 - Prove IsIntegrallyClosed A!
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
  have hb_ne : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
  have happrox : ∀ k : ℕ, ∃ r : A, a - r * b.1 ∈ 𝔪 ^ k := by
    have hx' : IsIntegral A (IsLocalization.mk' (FractionRing A) a
        ⟨b.1, mem_nonZeroDivisors_of_ne_zero hb_ne⟩) := hx
    obtain ⟨c, hc_ne, hc_dvd⟩ := exists_conductor_pow_dvd hb_ne hx'
    have hex_ord : ∀ u : A, u ≠ 0 → ∃ n : ℕ, u ∈ 𝔪 ^ n ∧ u ∉ 𝔪 ^ (n + 1) := by
      intro u hu
      have hnot : ¬ ∀ n : ℕ, u ∈ 𝔪 ^ n := by
        intro hall
        have hbot : u ∈ ⨅ n : ℕ, 𝔪 ^ n := Ideal.mem_iInf.mpr hall
        rw [Ideal.iInf_pow_eq_bot_of_isLocalRing 𝔪 (IsLocalRing.maximalIdeal.isMaximal A).ne_top] at hbot
        exact hu hbot
      push Not at hnot
      classical
      let n := Nat.find hnot
      have hn : u ∉ 𝔪 ^ n := Nat.find_spec hnot
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        rw [hn0, pow_zero, Ideal.one_eq_top] at hn
        exact hn Submodule.mem_top
      refine ⟨n - 1, ?_, ?_⟩
      · exact Classical.not_not.mp (Nat.find_min hnot (by omega))
      · rwa [Nat.sub_add_cancel hn_pos]
    have hex_in : ∀ u : A, u ≠ 0 → ∃ (n : ℕ) (p : MvPolynomial (Fin d) ℂ),
        p ≠ 0 ∧ p.IsHomogeneous n ∧ u ∈ 𝔪 ^ n ∧ u - aeval t p ∈ 𝔪 ^ (n + 1) := by
      intro u hu
      obtain ⟨n, hun, hun1⟩ := hex_ord u hu
      obtain ⟨p, hp_hom, hp_sub⟩ := hex_hom n u hun
      have hp_ne : p ≠ 0 := by
        intro h0
        rw [h0, map_zero, sub_zero] at hp_sub
        exact hun1 hp_sub
      exact ⟨n, p, hp_ne, hp_hom, hun, hp_sub⟩
    obtain ⟨nb, pb, hpb_ne, hpb_hom, hbn, hpb_sub⟩ := hex_in b.1 hb_ne
    obtain ⟨nc, pc, hpc_ne, hpc_hom, hcn, hpc_sub⟩ := hex_in c hc_ne
    have hin_mul : ∀ {u v : A} {nu nv : ℕ} {pu pv : MvPolynomial (Fin d) ℂ},
        pu.IsHomogeneous nu → pv.IsHomogeneous nv →
        u ∈ 𝔪 ^ nu → u - aeval t pu ∈ 𝔪 ^ (nu + 1) →
        v ∈ 𝔪 ^ nv → v - aeval t pv ∈ 𝔪 ^ (nv + 1) →
        u * v ∈ 𝔪 ^ (nu + nv) ∧ u * v - aeval t (pu * pv) ∈ 𝔪 ^ (nu + nv + 1) := by
      intro u v nu nv pu pv hpu hpv hun hpu_sub hvn hpv_sub
      constructor
      · rw [pow_add]; exact Ideal.mul_mem_mul hun hvn
      · rw [map_mul]
        have hident : u * v - aeval t pu * aeval t pv =
            (u - aeval t pu) * v + aeval t pu * (v - aeval t pv) := by ring
        rw [hident]
        apply Ideal.add_mem
        · have h1 := Ideal.mul_mem_mul hpu_sub hvn
          rw [← pow_add] at h1
          have heq : nu + 1 + nv = nu + nv + 1 := by omega
          rwa [heq] at h1
        · have haeu : aeval t pu ∈ 𝔪 ^ nu := by
            have h1 : aeval t pu = u - (u - aeval t pu) := by ring
            rw [h1]
            exact Ideal.sub_mem _ hun (Ideal.pow_le_pow_right (by omega) hpu_sub)
          have h2 := Ideal.mul_mem_mul haeu hpv_sub
          rw [← pow_add] at h2
          exact h2
    have hin_pow : ∀ {u : A} {nu : ℕ} {pu : MvPolynomial (Fin d) ℂ} (m : ℕ),
        pu.IsHomogeneous nu → u ∈ 𝔪 ^ nu → u - aeval t pu ∈ 𝔪 ^ (nu + 1) →
        u ^ m ∈ 𝔪 ^ (nu * m) ∧ u ^ m - aeval t (pu ^ m) ∈ 𝔪 ^ (nu * m + 1) := by
      intro u nu pu m hpu hun hpu_sub
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_succ]
        have h1 := hin_mul (hpu.pow m) hpu ihm.1 ihm.2 hun hpu_sub
        have heq : nu * m + nu = nu * (m + 1) := by ring
        rwa [heq] at h1
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      set a' := a - r * b.1
      by_cases ha'1 : a' ∈ 𝔪 ^ (k + 1)
      · exact ⟨r, ha'1⟩
      · have ha'_ne : a' ≠ 0 := fun h0 ↦ ha'1 (h0 ▸ Ideal.zero_mem _)
        obtain ⟨pa', hpa'_hom, hpa'_sub⟩ := hex_hom k a' hr
        have hpa'_ne : pa' ≠ 0 := fun h0 ↦ ha'1 (by simpa [h0] using hpa'_sub)
        have hdvd_a' : ∀ m : ℕ, 1 ≤ m → b.1 ^ m ∣ c * a' ^ m := by
          intro m _
          have hbin : a' ^ m = ∑ j ∈ Finset.range (m + 1),
              a ^ j * (- (r * b.1)) ^ (m - j) * (m.choose j : A) := by
            simpa [a', sub_eq_add_neg] using add_pow a (-(r * b.1)) m
          rw [hbin, Finset.mul_sum]
          apply Finset.dvd_sum
          intro j hj
          rw [Finset.mem_range] at hj
          obtain ⟨q, hq⟩ := hc_dvd j
          refine ⟨q * (-r) ^ (m - j) * (m.choose j : A), ?_⟩
          have hpow : b.1 ^ m = b.1 ^ j * b.1 ^ (m - j) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          calc c * (a ^ j * (-(r * b.1)) ^ (m - j) * (m.choose j : A))
              = (c * a ^ j) * ((-r) ^ (m - j) * b.1 ^ (m - j)) * (m.choose j : A) := by
                  rw [show -(r * b.1) = (-r) * b.1 by ring, mul_pow]; ring
            _ = (b.1 ^ j * q) * ((-r) ^ (m - j) * b.1 ^ (m - j)) * (m.choose j : A) := by rw [hq]
            _ = (b.1 ^ j * b.1 ^ (m - j)) * (q * (-r) ^ (m - j) * (m.choose j : A)) := by ring
            _ = b.1 ^ m * (q * (-r) ^ (m - j) * (m.choose j : A)) := by rw [← hpow]
        have hpoly_dvd : ∀ m : ℕ, 1 ≤ m → pb ^ m ∣ pc * pa' ^ m := by
          intro m hm
          obtain ⟨q, hq⟩ := hdvd_a' m hm
          have hq_ne : q ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hq
            exact mul_ne_zero hc_ne (pow_ne_zero m ha'_ne) hq
          obtain ⟨nq, pq, hpq_ne, hpq_hom, hqn, hpq_sub⟩ := hex_in q hq_ne
          have hL := hin_mul hpc_hom (hpa'_hom.pow m) hcn hpc_sub
            (hin_pow m hpa'_hom hr hpa'_sub).1 (hin_pow m hpa'_hom hr hpa'_sub).2
          have hR := hin_mul (hpb_hom.pow m) hpq_hom
            (hin_pow m hpb_hom hbn hpb_sub).1 (hin_pow m hpb_hom hbn hpb_sub).2 hqn hpq_sub
          have hdeg_eq : nc + k * m = nb * m + nq := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hmem : aeval t (pc * pa' ^ m) ∈ 𝔪 ^ (nc + k * m + 1) := by
                have h1 : c * a' ^ m ∈ 𝔪 ^ (nc + k * m + 1) := by
                  rw [hq]; exact Ideal.pow_le_pow_right (by omega) hR.1
                have h2 : aeval t (pc * pa' ^ m) = c * a' ^ m - (c * a' ^ m - aeval t (pc * pa' ^ m)) := by ring
                rw [h2]
                exact Ideal.sub_mem _ h1 hL.2
              have h0 := haeval_inj (nc + k * m) (pc * pa' ^ m) (hpc_hom.mul (hpa'_hom.pow m)) hmem
              exact mul_ne_zero hpc_ne (pow_ne_zero m hpa'_ne) h0
            · have hmem : aeval t (pb ^ m * pq) ∈ 𝔪 ^ (nb * m + nq + 1) := by
                have h1 : b.1 ^ m * q ∈ 𝔪 ^ (nb * m + nq + 1) := by
                  rw [← hq]; exact Ideal.pow_le_pow_right (by omega) hL.1
                have h2 : aeval t (pb ^ m * pq) = b.1 ^ m * q - (b.1 ^ m * q - aeval t (pb ^ m * pq)) := by ring
                rw [h2]
                exact Ideal.sub_mem _ h1 hR.2
              have h0 := haeval_inj (nb * m + nq) (pb ^ m * pq) ((hpb_hom.pow m).mul hpq_hom) hmem
              exact mul_ne_zero (pow_ne_zero m hpb_ne) hpq_ne h0
          have hsub_mem : aeval t (pc * pa' ^ m - pb ^ m * pq) ∈ 𝔪 ^ (nc + k * m + 1) := by
            rw [map_sub]
            have hident : aeval t (pc * pa' ^ m) - aeval t (pb ^ m * pq) =
                (b.1 ^ m * q - aeval t (pb ^ m * pq)) - (c * a' ^ m - aeval t (pc * pa' ^ m)) := by
              rw [hq]; ring
            rw [hident]
            exact Ideal.sub_mem _ (hdeg_eq ▸ hR.2) hL.2
          have hsub_hom : (pc * pa' ^ m - pb ^ m * pq).IsHomogeneous (nc + k * m) :=
            (hpc_hom.mul (hpa'_hom.pow m)).sub (hdeg_eq ▸ ((hpb_hom.pow m).mul hpq_hom))
          have hzero := haeval_inj (nc + k * m) _ hsub_hom hsub_mem
          exact ⟨pq, sub_eq_zero.mp hzero⟩
        obtain ⟨h, hh⟩ := dvd_of_pow_dvd_mul_pow hpc_ne hpoly_dvd
        have hnb_le : nb ≤ k := by
          by_contra hlt
          push Not at hlt
          have hpa'_0 : pa' = 0 := by
            ext s
            rw [coeff_zero]
            by_cases hdeg : s.sum (fun _ e ↦ e) = k
            · rw [hh, coeff_mul]
              apply Finset.sum_eq_zero
              intro x hx
              have hx' : x.1 + x.2 = s := by simpa using hx
              have hsum_eq : x.1.sum (fun _ e ↦ e) + x.2.sum (fun _ e ↦ e) = k := by
                rw [← hdeg, ← hx', Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
              have hne_nb : x.1.sum (fun _ e ↦ e) ≠ nb := by omega
              rw [hpb_hom.coeff_eq_zero hne_nb, zero_mul]
            · exact hpa'_hom.coeff_eq_zero hdeg
          exact hpa'_ne hpa'_0
        let h0 : MvPolynomial (Fin d) ℂ := h.homogeneousComponent (k - nb)
        have hh0_hom : h0.IsHomogeneous (k - nb) := homogeneousComponent_isHomogeneous (k - nb) h
        have hh0_eq : pa' = pb * h0 := by
          ext s
          by_cases hdeg : s.sum (fun _ e ↦ e) = k
          · rw [hh, coeff_mul, coeff_mul]
            apply Finset.sum_congr rfl
            intro x hx
            have hx' : x.1 + x.2 = s := by simpa using hx
            by_cases hx1 : x.1.sum (fun _ e ↦ e) = nb
            · have hx2 : x.2.sum (fun _ e ↦ e) = k - nb := by
                have hsum_eq : x.1.sum (fun _ e ↦ e) + x.2.sum (fun _ e ↦ e) = k := by
                  rw [← hdeg, ← hx', Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
                omega
              congr 1
              rw [coeff_homogeneousComponent, if_pos (show Finsupp.degree x.2 = k - nb from hx2)]
            · rw [hpb_hom.coeff_eq_zero hx1, zero_mul, zero_mul]
          · rw [hpa'_hom.coeff_eq_zero hdeg]
            have hmul_hom : (pb * h0).IsHomogeneous k := by
              have := hpb_hom.mul hh0_hom
              rwa [Nat.add_sub_of_le hnb_le] at this
            rw [hmul_hom.coeff_eq_zero hdeg]
        refine ⟨r + aeval t h0, ?_⟩
        have hstep : a - (r + aeval t h0) * b.1 =
            (a' - aeval t pa') - aeval t h0 * (b.1 - aeval t pb) := by
          rw [hh0_eq, map_mul]; simp only [a']; ring
        rw [hstep]
        apply Ideal.sub_mem _ hpa'_sub
        have hh0_mem : aeval t h0 ∈ 𝔪 ^ (k - nb) := by
          rw [h0.as_sum, map_sum]
          apply Ideal.sum_mem
          intro s hs
          have hdeg : s.sum (fun _ e ↦ e) = k - nb := by
            have hne : h0.coeff s ≠ 0 := Finsupp.mem_support_iff.mp hs
            by_contra hne_deg
            exact hne (hh0_hom.coeff_eq_zero hne_deg)
          rw [aeval_monomial, ← hdeg]
          apply Ideal.mul_mem_left
          rw [Finsupp.prod, Finsupp.sum]
          have hprod : ∀ S : Finset (Fin d), ∏ a ∈ S, t a ^ s a ∈ 𝔪 ^ ∑ a ∈ S, s a := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert i S hi ihS =>
              rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
              exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ht_mem i) (s i)) ihS
          exact hprod s.support
        have hmul := Ideal.mul_mem_mul hh0_mem hpb_sub
        rw [← pow_add] at hmul
        have heq : k - nb + (nb + 1) = k + 1 := by omega
        rwa [heq] at hmul
  have ha_dvd : b.1 ∣ a := by
    rw [← Ideal.mem_span_singleton]
    let M := A ⧸ Ideal.span {b.1}
    have : Module.Finite A M := Module.Finite.quotient A _
    have hmem_inf : (Ideal.Quotient.mk (Ideal.span {b.1}) a : M) ∈ ⨅ k : ℕ, 𝔪 ^ k • (⊤ : Submodule A M) := by
      rw [Submodule.mem_iInf]
      intro k
      obtain ⟨r, hr⟩ := happrox k
      have heq : (Ideal.Quotient.mk (Ideal.span {b.1}) a : M) =
          Ideal.Quotient.mk (Ideal.span {b.1}) (a - r * b.1) := by
        have hb0 : Ideal.Quotient.mk (Ideal.span {b.1}) b.1 = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton b.1))
        rw [map_sub, map_mul, hb0, mul_zero, sub_zero]
      rw [heq]
      have h1 : (a - r * b.1) • (1 : M) = Ideal.Quotient.mk (Ideal.span {b.1}) (a - r * b.1) := by
        change Ideal.Quotient.mk (Ideal.span {b.1}) (a - r * b.1) * 1 = _
        rw [mul_one]
      rw [← h1]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing 𝔪 (IsLocalRing.maximalIdeal.isMaximal A).ne_top] at hmem_inf
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem_inf
  obtain ⟨y, hy⟩ := ha_dvd
  refine ⟨y, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_comm, ← hy]

/-- Every smooth `ℂ`-algebra that is an integral domain is integrally closed. -/
private theorem smooth_isIntegrallyClosed
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.Smooth ℂ R] :
    IsIntegrallyClosed R := by
  have : Algebra.FinitePresentation ℂ R := Algebra.Smooth.finitePresentation
  have : Algebra.FiniteType ℂ R := inferInstance
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have : Algebra.FormallySmooth ℂ R := Algebra.Smooth.formallySmooth
  apply IsIntegrallyClosed.of_localization_maximal
  intro m _ hm_max
  have : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl (Localization.AtPrime m) inferInstance
  have : Algebra.FormallySmooth R (Localization.AtPrime m) :=
    Algebra.FormallySmooth.of_isLocalization m.primeCompl
  have : Algebra.FormallySmooth ℂ (Localization.AtPrime m) :=
    Algebra.FormallySmooth.comp ℂ R (Localization.AtPrime m)
  apply local_smooth_isIntegrallyClosed
  let A := Localization.AtPrime m
  let 𝔪 : Ideal A := IsLocalRing.maximalIdeal A
  have : Algebra.FiniteType ℂ (R ⧸ m) := Algebra.FiniteType.quotient ℂ m
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite ℂ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ m)
  have : Algebra.IsIntegral ℂ (R ⧸ m) := Algebra.IsIntegral.of_finite ℂ (R ⧸ m)
  have hbij_R : Function.Bijective (algebraMap ℂ (R ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  constructor
  · exact (algebraMap ℂ (A ⧸ 𝔪)).injective
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl x
    obtain ⟨c1, hc1⟩ := hbij_R.2 (Ideal.Quotient.mk m r)
    obtain ⟨c2, hc2⟩ := hbij_R.2 (Ideal.Quotient.mk m s.1)
    have hc2_ne : c2 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc2
      exact s.2 (Ideal.Quotient.eq_zero_iff_mem.mp hc2.symm)
    refine ⟨c1 / c2, ?_⟩
    apply Ideal.Quotient.eq.mpr
    have hmap_m : m.map (algebraMap R A) = 𝔪 :=
      IsLocalization.AtPrime.map_eq_maximalIdeal m A
    have h1 : algebraMap R A (r - algebraMap ℂ R c1) ∈ 𝔪 := by
      rw [← hmap_m]
      exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp
        (by rw [map_sub]; exact sub_eq_zero.mpr hc1.symm))
    have h2 : algebraMap R A (s.1 - algebraMap ℂ R c2) ∈ 𝔪 := by
      rw [← hmap_m]
      exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp
        (by rw [map_sub]; exact sub_eq_zero.mpr hc2.symm))
    have hs_unit : IsUnit (algebraMap R A s.1) := IsLocalization.map_units A s
    have hdiff : algebraMap R A s.1 * (algebraMap ℂ A (c1 / c2) - IsLocalization.mk' A r s) =
        algebraMap ℂ A (c1 / c2) * algebraMap R A (s.1 - algebraMap ℂ R c2) -
        algebraMap R A (r - algebraMap ℂ R c1) := by
      have hmk : algebraMap R A s.1 * IsLocalization.mk' A r s = algebraMap R A r :=
        IsLocalization.mk'_spec' A r s
      rw [mul_sub, hmk, map_sub, map_sub]
      have hc : algebraMap ℂ A (c1 / c2) * algebraMap R A (algebraMap ℂ R c2) =
          algebraMap R A (algebraMap ℂ R c1) := by
        rw [← IsScalarTower.algebraMap_apply ℂ R A, ← IsScalarTower.algebraMap_apply ℂ R A,
          ← map_mul, div_mul_cancel₀ c1 hc2_ne]
      linear_combination hc
    have hprod : algebraMap R A s.1 * (algebraMap ℂ A (c1 / c2) - IsLocalization.mk' A r s) ∈ 𝔪 := by
      rw [hdiff]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h2) h1
    exact (𝔪.unit_mul_mem_iff_mem hs_unit).mp hprod
end SmoothNormal

/-- Helper element `g ^ k` inside `Submonoid.powers g`. -/
private abbrev powMemPowers {R : Type*} [CommRing R] (g : R) (k : ℕ) : Submonoid.powers g :=
  ⟨g ^ k, ⟨k, rfl⟩⟩

/-- The affine blowup chart ring `R[I / g]` as a subalgebra of `Localization.Away g`. -/
private def blowupRing {R : Type*} [CommRing R] (I : Ideal R) {g : R} (hg : g ∈ I) :
    Subalgebra R (Localization.Away g) where
  carrier := { x | ∃ (k : ℕ) (c : R), c ∈ I ^ k ∧
    x = IsLocalization.mk' (Localization.Away g) c (powMemPowers g k) }
  mul_mem' := by
    rintro x y ⟨k1, c1, hc1, rfl⟩ ⟨k2, c2, hc2, rfl⟩
    refine ⟨k1 + k2, c1 * c2, by rw [pow_add]; exact Ideal.mul_mem_mul hc1 hc2, ?_⟩
    rw [← IsLocalization.mk'_mul]
    congr 1
    ext
    simp [powMemPowers, pow_add]
  one_mem' := ⟨0, 1, by simp, by
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    simp⟩
  add_mem' := by
    rintro x y ⟨k1, c1, hc1, rfl⟩ ⟨k2, c2, hc2, rfl⟩
    refine ⟨k1 + k2, c1 * g ^ k2 + c2 * g ^ k1, ?_, ?_⟩
    · apply Ideal.add_mem
      · rw [pow_add]
        exact Ideal.mul_mem_mul hc1 (Ideal.pow_mem_pow hg k2)
      · rw [pow_add, mul_comm]
        exact Ideal.mul_mem_mul hc2 (Ideal.pow_mem_pow hg k1)
    · rw [← IsLocalization.mk'_add]
      congr 1
      ext
      simp [pow_add]
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  algebraMap_mem' r := ⟨0, r, by simp, by
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    simp⟩

private lemma blowupRing_isDomain {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R)
    {g : R} (hg : g ∈ I) (hg0 : g ≠ 0) : IsDomain (blowupRing I hg) := by
  have hle : Submonoid.powers g ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg0)
  have : IsDomain (Localization.Away g) := IsLocalization.isDomain_localization hle
  infer_instance

private lemma blowupRing_g_nonZeroDivisor {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R)
    {g : R} (hg : g ∈ I) (hg0 : g ≠ 0) :
    algebraMap R (blowupRing I hg) g ∈ nonZeroDivisors (blowupRing I hg) := by
  have : IsDomain (blowupRing I hg) := blowupRing_isDomain I hg hg0
  apply mem_nonZeroDivisors_of_ne_zero
  intro h0
  have h1 : algebraMap R (Localization.Away g) g = 0 := congrArg Subtype.val h0
  have hle : Submonoid.powers g ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg0)
  exact hg0 (IsLocalization.injective (Localization.Away g) hle (by simpa using h1))

private lemma blowupRing_map_ideal {R : Type*} [CommRing R] (I : Ideal R) {g : R} (hg : g ∈ I) :
    I.map (algebraMap R (blowupRing I hg)) = Ideal.span {algebraMap R (blowupRing I hg) g} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    let x : blowupRing I hg :=
      ⟨IsLocalization.mk' (Localization.Away g) a (powMemPowers g 1), ⟨1, a, by simpa using ha, rfl⟩⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change algebraMap R (Localization.Away g) a =
      algebraMap R (Localization.Away g) g * IsLocalization.mk' (Localization.Away g) a (powMemPowers g 1)
    have hspec := IsLocalization.mk'_spec' (Localization.Away g) a (powMemPowers g 1)
    change algebraMap R (Localization.Away g) (g ^ 1) * _ = _ at hspec
    rw [pow_one] at hspec
    exact hspec.symm
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ hg

/-- Universal property of `blowupRing I hg`: any `φ : R →+* T` sending `g` to a non-zero-divisor
and `I` into `Ideal.span {φ g}` extends uniquely to `blowupRing I hg →+* T`. -/
private lemma blowupRing_existsUnique_lift {R T : Type*} [CommRing R] [IsDomain R] [CommRing T]
    (I : Ideal R) {g : R} (hg : g ∈ I) (hg0 : g ≠ 0)
    (φ : R →+* T) (hgnzd : φ g ∈ nonZeroDivisors T)
    (hI : I.map φ ≤ Ideal.span {φ g}) :
    ∃! ψ : blowupRing I hg →+* T, ψ.comp (algebraMap R (blowupRing I hg)) = φ := by
  have hle : Submonoid.powers g ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg0)
  have hpow_div : ∀ (k : ℕ) (c : R), c ∈ I ^ k → ∃ u : T, φ c = (φ g) ^ k * u := by
    intro k c hc
    have hmem : φ c ∈ (I ^ k).map φ := Ideal.mem_map_of_mem φ hc
    rw [Ideal.map_pow] at hmem
    have hle_k : (I.map φ) ^ k ≤ Ideal.span {(φ g) ^ k} := by
      rw [← Ideal.span_singleton_pow]
      exact pow_le_pow_left' hI k
    exact Ideal.mem_span_singleton.mp (hle_k hmem)
  have hcancel : ∀ (k : ℕ) {u v : T}, (φ g) ^ k * u = (φ g) ^ k * v → u = v := by
    intro k u v huv
    have hk : (φ g) ^ k ∈ nonZeroDivisors T := pow_mem hgnzd k
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp hk) _ (by rw [mul_sub, huv, sub_self]))
  have hspec_x : ∀ x : blowupRing I hg,
      ∃ (k : ℕ) (c : R) (u : T), c ∈ I ^ k ∧
        x.1 = IsLocalization.mk' (Localization.Away g) c (powMemPowers g k) ∧
        φ c = (φ g) ^ k * u := by
    intro x
    obtain ⟨k, c, hc, hx⟩ := x.2
    obtain ⟨u, hu⟩ := hpow_div k c hc
    exact ⟨k, c, u, hc, hx, hu⟩
  have huniq_u : ∀ {k1 k2 : ℕ} {c1 c2 : R} {u1 u2 : T},
      IsLocalization.mk' (Localization.Away g) c1 (powMemPowers g k1) =
        IsLocalization.mk' (Localization.Away g) c2 (powMemPowers g k2) →
      φ c1 = (φ g) ^ k1 * u1 → φ c2 = (φ g) ^ k2 * u2 → u1 = u2 := by
    intro k1 k2 c1 c2 u1 u2 heq hu1 hu2
    rw [IsLocalization.mk'_eq_iff_eq] at heq
    have hmulR : g ^ k2 * c1 = g ^ k1 * c2 := by
      have h1 : algebraMap R (Localization.Away g) (g ^ k2 * c1) =
          algebraMap R (Localization.Away g) (g ^ k1 * c2) := by
        simpa [powMemPowers, map_mul, mul_comm] using heq
      exact IsLocalization.injective (Localization.Away g) hle h1
    apply hcancel (k1 + k2)
    have hφ := congrArg φ hmulR
    rw [map_mul, map_mul, map_pow, map_pow, hu1, hu2] at hφ
    calc (φ g) ^ (k1 + k2) * u1 = (φ g) ^ k2 * ((φ g) ^ k1 * u1) := by rw [pow_add]; ring
      _ = (φ g) ^ k1 * ((φ g) ^ k2 * u2) := hφ
      _ = (φ g) ^ (k1 + k2) * u2 := by rw [pow_add]; ring
  choose fk fc fu hfc hfx hfu using hspec_x
  have hval : ∀ (x : blowupRing I hg) (k : ℕ) (c : R) (u : T),
      x.1 = IsLocalization.mk' (Localization.Away g) c (powMemPowers g k) →
      φ c = (φ g) ^ k * u → fu x = u :=
    fun x k c u hx hu ↦ huniq_u ((hfx x).symm.trans hx) (hfu x) hu
  let ψ : blowupRing I hg →+* T :=
    { toFun := fu
      map_one' := hval 1 0 1 1 (by symm; rw [IsLocalization.mk'_eq_iff_eq_mul]; simp) (by simp)
      map_mul' := fun x y ↦ by
        apply hval (x * y) (fk x + fk y) (fc x * fc y) (fu x * fu y)
        · change x.1 * y.1 = _
          rw [hfx x, hfx y, ← IsLocalization.mk'_mul]
          congr 1; ext; simp [pow_add]
        · rw [map_mul, hfu x, hfu y, pow_add]; ring
      map_zero' := hval 0 0 0 0 (by simp) (by simp)
      map_add' := fun x y ↦ by
        apply hval (x + y) (fk x + fk y) (fc x * g ^ fk y + fc y * g ^ fk x) (fu x + fu y)
        · change x.1 + y.1 = _
          rw [hfx x, hfx y, ← IsLocalization.mk'_add]
          congr 1
          ext
          simp [pow_add]
        · rw [map_add, map_mul, map_mul, map_pow, map_pow, hfu x, hfu y, pow_add]; ring }
  have hcomp : ψ.comp (algebraMap R (blowupRing I hg)) = φ := by
    ext r
    exact hval (algebraMap R (blowupRing I hg) r) 0 r (φ r)
      (by symm; rw [IsLocalization.mk'_eq_iff_eq_mul]; simp) (by simp)
  refine ⟨ψ, hcomp, fun ψ' hψ' ↦ ?_⟩
  ext x
  have hmul : (algebraMap R (blowupRing I hg) g) ^ fk x * x =
      algebraMap R (blowupRing I hg) (fc x) := by
    apply Subtype.ext
    change (algebraMap R (Localization.Away g) g) ^ fk x * x.1 = algebraMap R (Localization.Away g) (fc x)
    rw [hfx x, ← map_pow]
    exact IsLocalization.mk'_spec' (Localization.Away g) (fc x) (powMemPowers g (fk x))
  apply hcancel (fk x)
  have h1 := congrArg ψ' hmul
  have h2 := congrArg ψ hmul
  rw [map_mul, map_pow] at h1 h2
  have hψ'r : ∀ r, ψ' (algebraMap R (blowupRing I hg) r) = φ r := RingHom.congr_fun hψ'
  have hψr : ∀ r, ψ (algebraMap R (blowupRing I hg) r) = φ r := RingHom.congr_fun hcomp
  rw [hψ'r, hψ'r] at h1
  rw [hψr, hψr] at h2
  exact h1.trans h2.symm

/-- Part (2) saturation lemma on `blowupRing I hg`: if `(f)` is prime, `f ∈ I`, and
`f * c ∈ I^k → c ∈ I^(k-1)`, then the `g`-saturation of `(f)` in `R[I/g]` is `(f/g)`. -/
private lemma blowupRing_saturation_eq_span {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) {g f : R} (hg : g ∈ I) (hg0 : g ≠ 0) (hfI : f ∈ I)
    (hfprime : (Ideal.span {f}).IsPrime)
    (hdiv : ∀ k : ℕ, 1 ≤ k → ∀ c : R, f * c ∈ I ^ k → c ∈ I ^ (k - 1)) :
    let B := blowupRing I hg
    let h : B := ⟨IsLocalization.mk' (Localization.Away g) f (powMemPowers g 1),
      ⟨1, f, by simpa using hfI, rfl⟩⟩
    ∀ x : B, (∃ N : ℕ, (algebraMap R B g) ^ N * x ∈ Ideal.span {algebraMap R B f}) ↔
      x ∈ Ideal.span {h} := by
  intro B h x
  have hle : Submonoid.powers g ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg0)
  have hgh : algebraMap R B g * h = algebraMap R B f := by
    apply Subtype.ext
    change algebraMap R (Localization.Away g) g *
      IsLocalization.mk' (Localization.Away g) f (powMemPowers g 1) =
      algebraMap R (Localization.Away g) f
    have hspec := IsLocalization.mk'_spec' (Localization.Away g) f (powMemPowers g 1)
    change algebraMap R (Localization.Away g) (g ^ 1) * _ = _ at hspec
    rw [pow_one] at hspec
    exact hspec
  constructor
  · rintro ⟨N, hN⟩
    by_cases hgf : g ∈ Ideal.span {f}
    · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hgf
      have hunit : h * algebraMap R B u = 1 := by
        have hgnzd := blowupRing_g_nonZeroDivisor I hg hg0
        apply sub_eq_zero.mp
        apply (mem_nonZeroDivisors_iff_left.mp hgnzd)
        rw [mul_sub, mul_one, ← mul_assoc, hgh, ← map_mul, ← hu, sub_self]
      rw [Ideal.mem_span_singleton]
      exact ⟨algebraMap R B u * x, by rw [← mul_assoc, hunit, one_mul]⟩
    · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hN
      obtain ⟨k, c, hcI, hx⟩ := x.2
      obtain ⟨m, d, hdI, hy_eq⟩ := y.2
      have hval := congrArg Subtype.val hy
      change (algebraMap R (Localization.Away g) g) ^ N * x.1 =
        algebraMap R (Localization.Away g) f * y.1 at hval
      rw [hx, hy_eq] at hval
      -- Clear denominators by multiplying by algebraMap (g^k * g^m)
      have hclear := congrArg (algebraMap R (Localization.Away g) (g ^ k * g ^ m) * ·) hval
      have hspec1 := IsLocalization.mk'_spec' (Localization.Away g) c (powMemPowers g k)
      have hspec2 := IsLocalization.mk'_spec' (Localization.Away g) d (powMemPowers g m)
      have hL : algebraMap R (Localization.Away g) (g ^ k * g ^ m) *
          ((algebraMap R (Localization.Away g) g) ^ N *
            IsLocalization.mk' (Localization.Away g) c (powMemPowers g k)) =
          algebraMap R (Localization.Away g) (g ^ m * (g ^ N * c)) := by
        rw [map_mul, map_mul, map_mul, map_pow (algebraMap R (Localization.Away g)) g N]
        calc algebraMap R (Localization.Away g) (g ^ k) * algebraMap R (Localization.Away g) (g ^ m) *
              (algebraMap R (Localization.Away g) g ^ N *
                IsLocalization.mk' (Localization.Away g) c (powMemPowers g k))
            = algebraMap R (Localization.Away g) (g ^ m) *
              (algebraMap R (Localization.Away g) g ^ N *
                (algebraMap R (Localization.Away g) (g ^ k) *
                  IsLocalization.mk' (Localization.Away g) c (powMemPowers g k))) := by ring
          _ = algebraMap R (Localization.Away g) (g ^ m) *
              (algebraMap R (Localization.Away g) g ^ N * algebraMap R (Localization.Away g) c) := by
                rw [hspec1]
      have hR : algebraMap R (Localization.Away g) (g ^ k * g ^ m) *
          (algebraMap R (Localization.Away g) f *
            IsLocalization.mk' (Localization.Away g) d (powMemPowers g m)) =
          algebraMap R (Localization.Away g) (g ^ k * (f * d)) := by
        rw [map_mul, map_mul, map_mul]
        calc algebraMap R (Localization.Away g) (g ^ k) * algebraMap R (Localization.Away g) (g ^ m) *
              (algebraMap R (Localization.Away g) f *
                IsLocalization.mk' (Localization.Away g) d (powMemPowers g m))
            = algebraMap R (Localization.Away g) (g ^ k) *
              (algebraMap R (Localization.Away g) f *
                (algebraMap R (Localization.Away g) (g ^ m) *
                  IsLocalization.mk' (Localization.Away g) d (powMemPowers g m))) := by ring
          _ = algebraMap R (Localization.Away g) (g ^ k) *
              (algebraMap R (Localization.Away g) f * algebraMap R (Localization.Away g) d) := by
                rw [hspec2]
      rw [hL, hR] at hclear
      have hmulR : g ^ m * (g ^ N * c) = g ^ k * (f * d) :=
        IsLocalization.injective (Localization.Away g) hle hclear
      have hmemf : g ^ (m + N) * c ∈ Ideal.span {f} := by
        rw [pow_add, mul_assoc, hmulR, Ideal.mem_span_singleton]
        exact ⟨g ^ k * d, by ring⟩
      have hc_memf : c ∈ Ideal.span {f} := by
        rcases hfprime.mem_or_mem hmemf with hpow | hc
        · exact absurd (hfprime.mem_of_pow_mem (m + N) hpow) hgf
        · exact hc
      obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.mp hc_memf
      rw [Ideal.mem_span_singleton]
      cases k with
      | zero =>
        refine ⟨algebraMap R B (g * c'), ?_⟩
        apply Subtype.ext
        rw [hx]
        have hx0 : IsLocalization.mk' (Localization.Away g) c (powMemPowers g 0) =
            algebraMap R (Localization.Away g) c := by
          rw [IsLocalization.mk'_eq_iff_eq_mul]; simp
        rw [hx0, hc']
        change algebraMap R (Localization.Away g) (f * c') =
          h.1 * algebraMap R (Localization.Away g) (g * c')
        have hgh' : h.1 * algebraMap R (Localization.Away g) g = algebraMap R (Localization.Away g) f := by
          rw [mul_comm]; exact congrArg Subtype.val hgh
        rw [map_mul, map_mul, ← mul_assoc, hgh']
      | succ k =>
        have hc'_I : c' ∈ I ^ k := by
          have := hdiv (k + 1) (Nat.succ_pos k) c' (hc' ▸ hcI)
          simpa using this
        let y' : B := ⟨IsLocalization.mk' (Localization.Away g) c' (powMemPowers g k), ⟨k, c', hc'_I, rfl⟩⟩
        refine ⟨y', ?_⟩
        apply Subtype.ext
        change x.1 = h.1 * y'.1
        rw [hx]
        change IsLocalization.mk' (Localization.Away g) c (powMemPowers g (k + 1)) =
          IsLocalization.mk' (Localization.Away g) f (powMemPowers g 1) *
          IsLocalization.mk' (Localization.Away g) c' (powMemPowers g k)
        rw [← IsLocalization.mk'_mul, hc']
        congr 1
        ext
        simp [powMemPowers, pow_succ']
  · intro hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    refine ⟨1, ?_⟩
    rw [pow_one, ← mul_assoc, hgh]
    exact Ideal.mul_mem_right y _ (Ideal.subset_span rfl)

/-- For ideals `A, B ≤ I`, `(A ⊔ B) ^ (m + n) ≤ A ^ m * I ^ n ⊔ I ^ m * B ^ n`. -/
private lemma ideal_sup_pow_le {R : Type*} [CommRing R] {A B I : Ideal R} (m n : ℕ)
    (hA : A ≤ I) (hB : B ≤ I) :
    (A ⊔ B) ^ (m + n) ≤ A ^ m * I ^ n ⊔ I ^ m * B ^ n := by
  have hAB : A ⊔ B ≤ I := sup_le hA hB
  induction hN : m + n generalizing m n with
  | zero =>
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm hn
    simp
  | succ N ih =>
    cases m with
    | zero =>
      have hn : n = N + 1 := by omega
      subst hn
      simp only [pow_zero, one_mul]
      exact le_trans (pow_le_pow_left' hAB (N + 1)) le_sup_left
    | succ m =>
      cases n with
      | zero =>
        have hm : m = N := by omega
        subst m
        simp only [pow_zero, mul_one]
        exact le_trans (pow_le_pow_left' hAB (N + 1)) le_sup_right
      | succ n =>
        rw [pow_succ', Submodule.sup_mul]
        apply sup_le
        · have ih1 := ih m (n + 1) (by omega)
          have h1 : A * (A ⊔ B) ^ N ≤ A * (A ^ m * I ^ (n + 1) ⊔ I ^ m * B ^ (n + 1)) :=
            Ideal.mul_mono le_rfl ih1
          rw [Submodule.mul_sup] at h1
          refine le_trans h1 (sup_le ?_ ?_)
          · refine le_trans ?_ le_sup_left
            rw [← mul_assoc, ← pow_succ']
          · refine le_trans ?_ le_sup_right
            rw [← mul_assoc]
            exact Ideal.mul_mono (by rw [pow_succ']; exact Ideal.mul_mono hA le_rfl) le_rfl
        · have ih2 := ih (m + 1) n (by omega)
          have h2 : B * (A ⊔ B) ^ N ≤ B * (A ^ (m + 1) * I ^ n ⊔ I ^ (m + 1) * B ^ n) :=
            Ideal.mul_mono le_rfl ih2
          rw [Submodule.mul_sup] at h2
          refine le_trans h2 (sup_le ?_ ?_)
          · refine le_trans ?_ le_sup_left
            have : B * (A ^ (m + 1) * I ^ n) = A ^ (m + 1) * (B * I ^ n) := by ac_rfl
            rw [this]
            exact Ideal.mul_mono le_rfl (by rw [pow_succ']; exact Ideal.mul_mono hB le_rfl)
          · refine le_trans ?_ le_sup_right
            have : B * (I ^ (m + 1) * B ^ n) = I ^ (m + 1) * (B * B ^ n) := by ac_rfl
            rw [this, ← pow_succ']

/-- Helper: if `S` is a finite set of generators of `I` and for every `g ∈ S` we have
`∃ k, r * g^k ∈ I^(k+1)`, then `∃ K, ∀ x ∈ (Ideal.span S)^K, r * x ∈ I^(K+1)`. -/
private lemma exists_pow_mul_le_pow_succ {R : Type*} [CommRing R] (I : Ideal R) (r : R)
    (S : Finset R) (hS_le : (S : Set R) ⊆ I)
    (hS : ∀ g ∈ S, ∃ k : ℕ, r * g ^ k ∈ I ^ (k + 1)) :
    ∃ K : ℕ, ∀ x ∈ (Ideal.span (S : Set R)) ^ K, r * x ∈ I ^ (K + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, fun x hx ↦ by simp at hx; rw [hx, mul_zero]; exact Ideal.zero_mem _⟩
  | insert g S' hgS' ih =>
    have hS'_le : (S' : Set R) ⊆ I := fun x hx ↦ hS_le (by simp [hx])
    obtain ⟨K', hK'⟩ := ih hS'_le (fun a ha ↦ hS a (by simp [ha]))
    obtain ⟨k, hk⟩ := hS g (by simp)
    refine ⟨K' + k, fun x hx ↦ ?_⟩
    have hspan : Ideal.span (↑(insert g S') : Set R) = Ideal.span {g} ⊔ Ideal.span (S' : Set R) := by
      rw [Finset.coe_insert, Ideal.span_insert]
    rw [hspan] at hx
    have hA : Ideal.span {g} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr (hS_le (by simp))
    have hB : Ideal.span (S' : Set R) ≤ I := Ideal.span_le.mpr hS'_le
    have hx' : x ∈ (Ideal.span {g}) ^ k * I ^ K' ⊔ I ^ k * (Ideal.span (S' : Set R)) ^ K' := by
      have hle := ideal_sup_pow_le k K' hA hB
      rw [add_comm] at hx
      exact hle hx
    rw [Submodule.mem_sup] at hx'
    obtain ⟨x1, hx1, x2, hx2, rfl⟩ := hx'
    rw [mul_add]
    apply Ideal.add_mem
    · rw [Ideal.span_singleton_pow] at hx1
      refine Submodule.mul_induction_on hx1 (fun a ha b hb ↦ ?_)
        (fun a b ha hb ↦ by rw [mul_add]; exact Ideal.add_mem _ ha hb)
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have h1 : r * (g ^ k * q * b) = q * ((r * g ^ k) * b) := by ring
      rw [h1]
      apply Ideal.mul_mem_left
      have h2 := Ideal.mul_mem_mul hk hb
      rw [← pow_add] at h2
      have heq : k + 1 + K' = K' + k + 1 := by omega
      rwa [heq] at h2
    · refine Submodule.mul_induction_on hx2 (fun a ha b hb ↦ ?_)
        (fun a b ha hb ↦ by rw [mul_add]; exact Ideal.add_mem _ ha hb)
      have h1 : r * (a * b) = a * (r * b) := by ring
      rw [h1]
      have h2 := Ideal.mul_mem_mul ha (hK' b hb)
      rw [← pow_add] at h2
      have heq : k + (K' + 1) = K' + k + 1 := by omega
      rwa [heq] at h2

/-- Part (3a) algebraic core: if `I` is a nonzero finitely generated prime ideal of a domain `R`,
and `r ∈ (g) * R[I/g]` for all nonzero `g ∈ I`, then `r ∈ I`. -/
private lemma mem_of_mem_blowupRing_principal {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI_prime : I.IsPrime) (hI_ne : I ≠ ⊥) {r : R}
    (hr : ∀ (g : R) (hg : g ∈ I), g ≠ 0 →
      algebraMap R (blowupRing I hg) r ∈ Ideal.span {algebraMap R (blowupRing I hg) g}) :
    r ∈ I := by
  by_contra hr_not
  have hr0 : r ≠ 0 := fun h0 ↦ hr_not (h0 ▸ Ideal.zero_mem I)
  obtain ⟨S, hS_eq⟩ := IsNoetherian.noetherian I
  classical
  let S' := S.filter (· ≠ 0)
  have hS'_eq : Ideal.span (S' : Set R) = I := by
    apply le_antisymm
    · rw [← hS_eq]; exact Ideal.span_mono (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
    · rw [← hS_eq, Ideal.span_le]
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact Ideal.zero_mem _
      · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx, hx0⟩))
  have hS'_cond : ∀ g ∈ S', ∃ k : ℕ, r * g ^ k ∈ I ^ (k + 1) := by
    intro g hgS'
    have hgI : g ∈ I := hS'_eq ▸ Ideal.subset_span hgS'
    have hg0 : g ≠ 0 := (Finset.mem_filter.mp hgS').2
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hr g hgI hg0)
    obtain ⟨k, c, hcI, hy_eq⟩ := y.2
    have hval := congrArg Subtype.val hy
    change algebraMap R (Localization.Away g) r = algebraMap R (Localization.Away g) g * y.1 at hval
    rw [hy_eq] at hval
    have hmul := congrArg (algebraMap R (Localization.Away g) (g ^ k) * ·) hval
    have hspec := IsLocalization.mk'_spec' (Localization.Away g) c (powMemPowers g k)
    have hL : algebraMap R (Localization.Away g) (g ^ k) * algebraMap R (Localization.Away g) r =
        algebraMap R (Localization.Away g) (r * g ^ k) := by rw [← map_mul, mul_comm]
    have hR : algebraMap R (Localization.Away g) (g ^ k) *
        (algebraMap R (Localization.Away g) g * IsLocalization.mk' (Localization.Away g) c (powMemPowers g k)) =
        algebraMap R (Localization.Away g) (g * c) := by
      calc algebraMap R (Localization.Away g) (g ^ k) *
            (algebraMap R (Localization.Away g) g * IsLocalization.mk' (Localization.Away g) c (powMemPowers g k))
          = algebraMap R (Localization.Away g) g *
            (algebraMap R (Localization.Away g) (g ^ k) *
              IsLocalization.mk' (Localization.Away g) c (powMemPowers g k)) := by ring
        _ = algebraMap R (Localization.Away g) g * algebraMap R (Localization.Away g) c := by rw [hspec]
        _ = algebraMap R (Localization.Away g) (g * c) := (map_mul _ _ _).symm
    rw [hL, hR] at hmul
    have hle : Submonoid.powers g ≤ nonZeroDivisors R :=
      Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg0)
    have heqR : r * g ^ k = g * c := IsLocalization.injective (Localization.Away g) hle hmul
    refine ⟨k, ?_⟩
    rw [heqR, pow_succ']
    exact Ideal.mul_mem_mul hgI hcI
  obtain ⟨K, hK⟩ := exists_pow_mul_le_pow_succ I r S' (fun x hx ↦ hS'_eq ▸ Ideal.subset_span hx) hS'_cond
  rw [hS'_eq] at hK
  let Rr := Localization.Away r
  have hler : Submonoid.powers r ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hr0)
  have : IsDomain Rr := IsLocalization.isDomain_localization hler
  have : IsNoetherianRing Rr := IsLocalization.isNoetherianRing (Submonoid.powers r) Rr inferInstance
  let J : Ideal Rr := I.map (algebraMap R Rr)
  let N : Ideal Rr := (I ^ K).map (algebraMap R Rr)
  have hN_fg : N.FG := IsNoetherian.noetherian N
  have hN_le : N ≤ J • N := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hrx : r * x ∈ I ^ (K + 1) := hK x hx
    have hr_unit : IsUnit (algebraMap R Rr r) := IsLocalization.Away.algebraMap_isUnit r
    obtain ⟨u, hu⟩ := hr_unit
    have h1 : algebraMap R Rr x = (u⁻¹ : Rrˣ) * algebraMap R Rr (r * x) := by
      rw [map_mul, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
    rw [Ideal.mem_comap, h1]
    apply Ideal.mul_mem_left
    have hmem : algebraMap R Rr (r * x) ∈ (I ^ (K + 1)).map (algebraMap R Rr) :=
      Ideal.mem_map_of_mem _ hrx
    rw [pow_succ', Ideal.map_mul] at hmem
    simpa [smul_eq_mul, J, N] using hmem
  obtain ⟨u, hu1, huN⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J N hN_fg hN_le
  obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hI_ne (le_antisymm (fun a ha ↦ hall a ha) bot_le)
  have haK : a ^ K ∈ I ^ K := Ideal.pow_mem_pow haI K
  have han0 : algebraMap R Rr (a ^ K) ≠ 0 := by
    intro h0
    exact pow_ne_zero K ha0 (IsLocalization.injective Rr hler (by simpa using h0))
  have hu0 : u = 0 := by
    have hmul0 : u * algebraMap R Rr (a ^ K) = 0 := huN _ (Ideal.mem_map_of_mem _ haK)
    exact (mul_eq_zero.mp hmul0).resolve_right han0
  rw [hu0, zero_sub] at hu1
  have h1J : (1 : Rr) ∈ J := by
    have hneg := Submodule.neg_mem J hu1
    rwa [neg_neg] at hneg
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers r) Rr] at h1J
  obtain ⟨⟨⟨a', ha'I⟩, ⟨s, ⟨m, rfl⟩⟩⟩, hs⟩ := h1J
  have hmul : r ^ m = a' := by
    have : algebraMap R Rr (r ^ m) = algebraMap R Rr a' := by
      simpa using hs
    exact IsLocalization.injective Rr hler this
  exact hr_not (hI_prime.mem_of_pow_mem m (hmul ▸ ha'I))

/-- Part (3b) algebraic core: if `R` is Noetherian integrally closed domain, `I ≠ ⊥`, and
`x : FractionRing R` lies in `blowupRing I hg` (mapped into `FractionRing R`) for every nonzero `g ∈ I`,
then `x ∈ range (algebraMap R (FractionRing R))`. -/
private lemma mem_range_of_mem_blowupRing_forall {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R]
    (I : Ideal R) (hI_ne : I ≠ ⊥) {x : FractionRing R}
    (hx : ∀ (g : R), g ∈ I → g ≠ 0 →
      ∃ (k : ℕ) (c : R), c ∈ I ^ k ∧
        algebraMap R (FractionRing R) (g ^ k) * x = algebraMap R (FractionRing R) c) :
    ∃ r : R, algebraMap R (FractionRing R) r = x := by
  obtain ⟨S, hS_eq⟩ := IsNoetherian.noetherian I
  classical
  let S' := S.filter (· ≠ 0)
  have hS'_eq : Ideal.span (S' : Set R) = I := by
    apply le_antisymm
    · rw [← hS_eq]; exact Ideal.span_mono (fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1)
    · rw [← hS_eq, Ideal.span_le]
      intro a ha
      by_cases ha0 : a = 0
      · rw [ha0]; exact Ideal.zero_mem _
      · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp ha, ha0⟩))
  have hsmul_sub : ∀ (T : Finset R), (T : Set R) ⊆ I → (∀ g ∈ T, g ≠ 0) →
      ∃ K : ℕ, ∀ y ∈ (Ideal.span (T : Set R)) ^ K,
        x * algebraMap R (FractionRing R) y ∈
          Submodule.map (Algebra.linearMap R (FractionRing R)) (I ^ K) := by
    intro T hT_le hT_ne
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨1, fun y hy ↦ by simp at hy; rw [hy, map_zero, mul_zero]; exact Submodule.zero_mem _⟩
    | insert g T' hgT' ih =>
      obtain ⟨K', hK'⟩ := ih (fun a ha ↦ hT_le (by simp [ha])) (fun a ha ↦ hT_ne a (by simp [ha]))
      obtain ⟨k, c, hcI, hgx⟩ := hx g (hT_le (by simp)) (hT_ne g (by simp))
      refine ⟨K' + k, fun y hy ↦ ?_⟩
      have hspan : Ideal.span (↑(insert g T') : Set R) = Ideal.span {g} ⊔ Ideal.span (T' : Set R) := by
        rw [Finset.coe_insert, Ideal.span_insert]
      rw [hspan] at hy
      have hA : Ideal.span {g} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr (hT_le (by simp))
      have hB : Ideal.span (T' : Set R) ≤ I := Ideal.span_le.mpr (fun a ha ↦ hT_le (by simp [ha]))
      have hy' : y ∈ (Ideal.span {g}) ^ k * I ^ K' ⊔ I ^ k * (Ideal.span (T' : Set R)) ^ K' := by
        have hle := ideal_sup_pow_le k K' hA hB
        rw [add_comm] at hy
        exact hle hy
      rw [Submodule.mem_sup] at hy'
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := hy'
      rw [map_add, mul_add]
      apply Submodule.add_mem
      · rw [Ideal.span_singleton_pow] at hy1
        refine Submodule.mul_induction_on hy1 (fun a ha b hb ↦ ?_)
          (fun a b ha hb ↦ by rw [map_add, mul_add]; exact Submodule.add_mem _ ha hb)
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
        have h1 : x * algebraMap R (FractionRing R) (g ^ k * q * b) =
            algebraMap R (FractionRing R) (q * (c * b)) := by
          rw [map_mul, map_mul, map_mul, map_mul]
          calc x * (algebraMap R (FractionRing R) (g ^ k) * algebraMap R (FractionRing R) q *
                algebraMap R (FractionRing R) b)
              = (algebraMap R (FractionRing R) (g ^ k) * x) *
                (algebraMap R (FractionRing R) q * algebraMap R (FractionRing R) b) := by ring
            _ = algebraMap R (FractionRing R) c *
                (algebraMap R (FractionRing R) q * algebraMap R (FractionRing R) b) := by rw [hgx]
            _ = algebraMap R (FractionRing R) q *
                (algebraMap R (FractionRing R) c * algebraMap R (FractionRing R) b) := by ring
        rw [h1]
        refine ⟨q * (c * b), ?_, rfl⟩
        apply Ideal.mul_mem_left
        rw [pow_add, mul_comm]
        exact Ideal.mul_mem_mul hcI hb
      · refine Submodule.mul_induction_on hy2 (fun a ha b hb ↦ ?_)
          (fun a b ha hb ↦ by rw [map_add, mul_add]; exact Submodule.add_mem _ ha hb)
        obtain ⟨d, hd, hdeq⟩ := hK' b hb
        refine ⟨a * d, by rw [pow_add, mul_comm]; exact Ideal.mul_mem_mul ha hd, ?_⟩
        change algebraMap R (FractionRing R) (a * d) = x * algebraMap R (FractionRing R) (a * b)
        rw [map_mul, map_mul, ← mul_assoc, mul_comm x, mul_assoc]
        congr 1
  obtain ⟨K, hK⟩ := hsmul_sub S' (fun a ha ↦ hS'_eq ▸ Ideal.subset_span ha)
    (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  rw [hS'_eq] at hK
  let N : Submodule R (FractionRing R) := Submodule.map (Algebra.linearMap R (FractionRing R)) (I ^ K)
  have hN_fg : N.FG := (IsNoetherian.noetherian (I ^ K)).map _
  have hN_ne : N ≠ ⊥ := by
    obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hI_ne (le_antisymm (fun a ha ↦ hall a ha) bot_le)
    intro hbot
    have hmem : algebraMap R (FractionRing R) (a ^ K) ∈ N := ⟨a ^ K, Ideal.pow_mem_pow haI K, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact pow_ne_zero K ha0 (IsFractionRing.injective R (FractionRing R) (by simpa using hmem))
  have hN_mul : ∀ n ∈ N, x • n ∈ N := by
    rintro _ ⟨y, hy, rfl⟩
    exact hK y hy
  have hint : IsIntegral R x := isIntegral_of_smul_mem_submodule N hN_ne hN_fg x hN_mul
  exact (isIntegrallyClosed_iff (FractionRing R)).mp inferInstance hint

-- ============================================================================
-- Module 4B - Scheme-theoretic blowup charts
-- ============================================================================

private lemma subsingleton_gamma_bot (X : Scheme.{u}) : Subsingleton Γ(X, ⊥) :=
  ⟨fun a b ↦ TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun _ : Empty ↦ ⊥) ⊥
    (fun e ↦ e.elim) (fun _ hx ↦ False.elim hx) a b (fun e ↦ e.elim)⟩

private lemma nonZeroDivisors_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {a : R} (ha : a ∈ nonZeroDivisors R) : e a ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff_left]
  intro s hs
  obtain ⟨r, rfl⟩ := e.surjective s
  rw [← map_mul] at hs
  have hr : r = 0 := (mem_nonZeroDivisors_iff_left.mp ha) r (e.injective (hs.trans (map_zero e).symm))
  rw [hr, map_zero]

private lemma ideal_comap_affine {X Y : Scheme} (K : Y.IdealSheafData) (f : X ⟶ Y)
    (U : Y.affineOpens) (V : X.affineOpens) (hV : V.1 ≤ f ⁻¹ᵁ U.1) :
    (K.comap f).ideal V = (K.ideal U).map (f.appLE U.1 V.1 hV).hom := by
  let c := K.subschemeι
  let g := pullback.fst f c
  let h := pullback.snd f c
  have H : IsPullback g h f c := IsPullback.of_hasPullback _ _
  have hle_h : g ⁻¹ᵁ V.1 ≤ h ⁻¹ᵁ c ⁻¹ᵁ U.1 := by
    rw [← Scheme.Hom.comp_preimage h c, ← H.w, Scheme.Hom.comp_preimage g f]
    exact (Scheme.Hom.preimage_mono g) hV
  have e : g ⁻¹ᵁ V.1 = (g ⁻¹ᵁ V.1) ⊓ (h ⁻¹ᵁ c ⁻¹ᵁ U.1) := (inf_eq_left.mpr hle_h).symm
  have hsec := (isIso_pushoutSection_iff H le_rfl hV e).mp
    (isIso_pushoutSection_of_isAffineOpen H le_rfl hV e U.2 (U.2.preimage c) V.2)
  have hsec' : IsPushout (f.appLE U.1 V.1 hV) (c.app U) (g.app V.1)
      (h.appLE (c ⁻¹ᵁ U.1) (g ⁻¹ᵁ V.1) hle_h) := by
    simpa only [Scheme.Hom.appLE_eq_app] using hsec
  change g.ker.ideal V = _
  rw [Scheme.Hom.ker_apply, ker_pushout hsec' (c.app_surjective U.1 U.2), ← Scheme.Hom.ker_apply c U]
  simp [c]

private lemma mem_ideal_of_cover {X : Scheme} (I : X.IdealSheafData) (W : X.affineOpens)
    (s : Γ(X, W)) {ι : Type*} (U : ι → X.affineOpens)
    (hU_le : ∀ i, (U i).1 ≤ W.1) (hU_cov : W.1 ≤ ⨆ i, (U i).1)
    (hs : ∀ i, (X.presheaf.map (homOfLE (hU_le i)).op).hom s ∈ I.ideal (U i)) :
    s ∈ I.ideal W := by
  let c := I.subschemeι
  rw [← I.ker_subschemeι, Scheme.Hom.ker_apply, RingHom.mem_ker]
  have hcov_sub : c ⁻¹ᵁ W.1 = ⨆ i, c ⁻¹ᵁ (U i).1 := by
    apply le_antisymm
    · intro x hx
      have hmem : c x ∈ ⨆ i, (U i).1 := hU_cov hx
      rw [TopologicalSpace.Opens.mem_iSup] at hmem ⊢
      exact hmem
    · exact iSup_le fun i ↦ (Scheme.Hom.preimage_mono c) (hU_le i)
  apply TopCat.Sheaf.eq_of_locally_eq' I.subscheme.sheaf (fun i ↦ c ⁻¹ᵁ (U i).1) (c ⁻¹ᵁ W.1)
    (fun i ↦ homOfLE ((Scheme.Hom.preimage_mono c) (hU_le i)))
    (by intro x hx; rwa [← hcov_sub])
  intro i
  change (I.subscheme.presheaf.map (homOfLE _).op).hom ((c.app W.1).hom s) =
    (I.subscheme.presheaf.map (homOfLE _).op).hom 0
  rw [map_zero]
  have hnat := c.naturality (homOfLE (hU_le i)).op
  have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat) s
  change (c.app (U i).1).hom ((X.presheaf.map (homOfLE (hU_le i)).op).hom s) =
    (I.subscheme.presheaf.map (homOfLE _).op).hom ((c.app W.1).hom s) at h1
  rw [← h1]
  have hsi : (X.presheaf.map (homOfLE (hU_le i)).op).hom s ∈ c.ker.ideal (U i) := by
    rw [I.ker_subschemeι]; exact hs i
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hsi
  exact hsi

private lemma isEffectiveCartierIdeal_of_spec {R : CommRingCat.{u}}
    (I : (Spec R).IdealSheafData) (a : Γ(Spec R, ⊤))
    (ha : a ∈ nonZeroDivisors Γ(Spec R, ⊤))
    (hgen : I.ideal ⟨⊤, isAffineOpen_top (Spec R)⟩ = Ideal.span {a}) :
    IsEffectiveCartierIdeal I := fun _ ↦ ⟨⟨⊤, isAffineOpen_top (Spec R)⟩, trivial, a, ha, hgen⟩

private lemma nonZeroDivisors_basicOpen {X : Scheme} (W : X.affineOpens) (s e : Γ(X, W))
    (he : e ∈ nonZeroDivisors Γ(X, W)) :
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom e ∈ nonZeroDivisors Γ(X, X.basicOpen s) := by
  let := W.2.isLocalization_basicOpen s
  rw [mem_nonZeroDivisors_iff_left]
  intro z hz
  obtain ⟨⟨y, ⟨t, ⟨m, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) z
  have hmul : IsLocalization.mk' Γ(X, X.basicOpen s) (e * y) (powMemPowers s m) = 0 := by
    have h1 : algebraMap Γ(X, W) Γ(X, X.basicOpen s) e *
        IsLocalization.mk' Γ(X, X.basicOpen s) y (powMemPowers s m) =
        IsLocalization.mk' Γ(X, X.basicOpen s) (e * y) (powMemPowers s m) := by
      rw [← IsLocalization.mk'_one (M := Submonoid.powers s) Γ(X, X.basicOpen s) e,
        ← IsLocalization.mk'_mul]
      congr 1; ext; simp
    exact h1.symm.trans hz
  rw [IsLocalization.mk'_eq_zero_iff] at hmul
  obtain ⟨⟨u, ⟨n, rfl⟩⟩, hu⟩ := hmul
  have hsn_y : s ^ n * y = 0 :=
    (mem_nonZeroDivisors_iff_left.mp he) (s ^ n * y) (by
      calc e * (s ^ n * y) = s ^ n * (e * y) := by ring
        _ = 0 := hu)
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨powMemPowers s n, hsn_y⟩

private lemma isEffectiveCartierIdeal_comap_open {B : Scheme} (U : B.Opens) (K : B.IdealSheafData)
    (hK : IsEffectiveCartierIdeal K) : IsEffectiveCartierIdeal (K.comap U.ι) := by
  intro x
  obtain ⟨W0, hxW0, e, he_nzd, he_gen⟩ := hK (U.ι x)
  obtain ⟨s, hs_le, hxs⟩ := W0.2.exists_basicOpen_le (V := U) ⟨U.ι x, x.2⟩ hxW0
  let Wb : B.affineOpens := B.affineBasicOpen s
  have hIm : U.ι ''ᵁ (U.ι ⁻¹ᵁ Wb.1) = Wb.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
    exact hs_le
  have hpre_aff : IsAffineOpen (U.ι ⁻¹ᵁ Wb.1) := by
    have hAffIm : IsAffineOpen (U.ι ''ᵁ (U.ι ⁻¹ᵁ Wb.1)) := by rw [hIm]; exact Wb.2
    let : IsAffine (U.ι ''ᵁ (U.ι ⁻¹ᵁ Wb.1)).toScheme := hAffIm
    exact IsAffine.of_isIso (U.ι.isoImage (U.ι ⁻¹ᵁ Wb.1)).hom
  let V : U.toScheme.affineOpens := ⟨U.ι ⁻¹ᵁ Wb.1, hpre_aff⟩
  have hIso : IsIso (U.ι.app Wb.1) := by
    have hcomp : U.ι.app Wb.1 ≫ (U.ι.appIso (U.ι ⁻¹ᵁ Wb.1)).inv =
        B.presheaf.map (homOfLE (Set.image_preimage_subset U.ι Wb.1.1)).op :=
      U.ι.app_appIso_inv _
    have heq : U.ι.app Wb.1 = B.presheaf.map (eqToHom hIm).op ≫ (U.ι.appIso (U.ι ⁻¹ᵁ Wb.1)).hom := by
      rw [← cancel_mono (U.ι.appIso (U.ι ⁻¹ᵁ Wb.1)).inv, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, hcomp]
      congr 1
    rw [heq]
    infer_instance
  let eIso : Γ(B, Wb) ≃+* Γ(U.toScheme, V) := (asIso (U.ι.app Wb.1)).commRingCatIsoToRingEquiv
  let e' : Γ(B, Wb) := (B.presheaf.map (homOfLE (B.basicOpen_le s)).op).hom e
  have he'_nzd : e' ∈ nonZeroDivisors Γ(B, Wb) := nonZeroDivisors_basicOpen W0 s e he_nzd
  have he'_gen : K.ideal Wb = Ideal.span {e'} := by
    rw [← K.map_ideal_basicOpen W0 s, he_gen, Ideal.map_span, Set.image_singleton]
    rfl
  refine ⟨V, hxs, eIso e', nonZeroDivisors_of_ringEquiv eIso he'_nzd, ?_⟩
  rw [ideal_comap_affine K U.ι Wb V le_rfl, Scheme.Hom.appLE_eq_app, he'_gen, Ideal.map_span,
    Set.image_singleton]
  rfl

private lemma closure_ideal_eq_saturation {B : Scheme} (L K : B.IdealSheafData)
    (hK : IsEffectiveCartierIdeal K) (W : B.affineOpens)
    (a : Γ(B, W)) (ha : K.ideal W = Ideal.span {a}) :
    let V : B.Opens := K.support.compl
    ∀ x : Γ(B, W), x ∈ ((L.comap V.ι).map V.ι).ideal W ↔
      ∃ N : ℕ, a ^ N * x ∈ L.ideal W := by
  intro V x
  let : IsAffineHom V.ι := cartier_complement_affine hK
  let f := (L.comap V.ι).subschemeι ≫ V.ι
  have : QuasiCompact f := by dsimp only [f]; infer_instance
  change x ∈ f.ker.ideal W ↔ _
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  let Ba : B.affineOpens := B.affineBasicOpen a
  have hImage : V.ι ''ᵁ V.ι ⁻¹ᵁ W.1 = Ba.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact complement_inter_eq_basicOpen K W a ha
  have hle : Ba.1 ≤ W.1 := B.basicOpen_le a
  have hpre_eq : V.ι ⁻¹ᵁ W.1 = V.ι ⁻¹ᵁ Ba.1 := by
    ext y
    change V.ι y ∈ W.1 ↔ V.ι y ∈ Ba.1
    rw [← hImage]
    constructor
    · intro hy; exact ⟨y, hy, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      have : z = y := V.ι.isOpenEmbedding.injective hzy
      rwa [← this]
  let c := (L.comap V.ι).subschemeι
  have hW_aff : IsAffineOpen (V.ι ⁻¹ᵁ W.1) := by
    have hAffIm : IsAffineOpen (V.ι ''ᵁ V.ι ⁻¹ᵁ W.1) := by rw [hImage]; exact Ba.2
    let : IsAffine (V.ι ''ᵁ V.ι ⁻¹ᵁ W.1).toScheme := hAffIm
    exact IsAffine.of_isIso (V.ι.isoImage (V.ι ⁻¹ᵁ W.1)).hom
  let VW : V.toScheme.affineOpens := ⟨V.ι ⁻¹ᵁ W.1, hW_aff⟩
  have hf_ker : (f.app W.1).hom x = 0 ↔ (V.ι.app W.1).hom x ∈ (L.comap V.ι).ideal VW := by
    have hck : (L.comap V.ι).ideal VW = c.ker.ideal VW := by rw [(L.comap V.ι).ker_subschemeι]
    rw [hck, Scheme.Hom.ker_apply, RingHom.mem_ker]
    rfl
  rw [hf_ker]
  have hVW_le : VW.1 ≤ V.ι ⁻¹ᵁ Ba.1 := le_of_eq hpre_eq
  have hcomap_eq : (L.comap V.ι).ideal VW =
      (L.ideal Ba).map (V.ι.appLE Ba.1 VW.1 hVW_le).hom :=
    ideal_comap_affine L V.ι Ba VW hVW_le
  have hIso : IsIso (V.ι.appLE Ba.1 VW.1 hVW_le) := by
    have h3 : B.presheaf.map (eqToHom hImage).op ≫ (V.ι.appIso VW.1).hom =
        V.ι.appLE Ba.1 VW.1 hVW_le := by
      rw [← cancel_mono (V.ι.appIso VW.1).inv, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, V.ι.appLE_appIso_inv hVW_le]
      congr 1
    rw [← h3]
    infer_instance
  let eIso := asIso (V.ι.appLE Ba.1 VW.1 hVW_le)
  have hmem_iff : (V.ι.app W.1).hom x ∈ (L.comap V.ι).ideal VW ↔
      (B.presheaf.map (homOfLE hle).op).hom x ∈ L.ideal Ba := by
    rw [hcomap_eq]
    have hfactor : B.presheaf.map (homOfLE hle).op ≫ eIso.hom = V.ι.app W.1 :=
      (V.ι.map_appLE hVW_le (homOfLE hle).op).trans (Scheme.Hom.appLE_eq_app V.ι)
    have hx_eq : (V.ι.app W.1).hom x = eIso.hom.hom ((B.presheaf.map (homOfLE hle).op).hom x) := by
      rw [← hfactor]; rfl
    rw [hx_eq]
    constructor
    · intro hmem
      have hcomp_id : eIso.inv.hom.comp (V.ι.appLE Ba.1 VW.1 hVW_le).hom = RingHom.id _ := by
        ext y
        change (eIso.hom ≫ eIso.inv).hom y = y
        rw [Iso.hom_inv_id]; rfl
      have hinv : eIso.inv.hom (eIso.hom.hom ((B.presheaf.map (homOfLE hle).op).hom x)) =
          (B.presheaf.map (homOfLE hle).op).hom x := by
        change (eIso.hom ≫ eIso.inv).hom _ = _
        rw [Iso.hom_inv_id]; rfl
      have h1 : eIso.inv.hom (eIso.hom.hom ((B.presheaf.map (homOfLE hle).op).hom x)) ∈
          Ideal.map (eIso.inv.hom.comp (V.ι.appLE Ba.1 VW.1 hVW_le).hom) (L.ideal Ba) := by
        rw [← Ideal.map_map]
        exact Ideal.mem_map_of_mem eIso.inv.hom hmem
      rw [hcomp_id, Ideal.map_id, hinv] at h1
      exact h1
    · intro hmem
      exact Ideal.mem_map_of_mem eIso.hom.hom hmem
  rw [hmem_iff, ← L.map_ideal_basicOpen W a]
  let := W.2.isLocalization_basicOpen a
  change algebraMap Γ(B, W) Γ(B, B.basicOpen a) x ∈
    Ideal.map (algebraMap Γ(B, W) Γ(B, B.basicOpen a)) (L.ideal W) ↔ _
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers a) Γ(B, B.basicOpen a)]
  constructor
  · rintro ⟨⟨⟨y, hyL⟩, ⟨s, ⟨k, rfl⟩⟩⟩, hs⟩
    have hloc : algebraMap Γ(B, W) Γ(B, B.basicOpen a) (a ^ k * x) =
        algebraMap Γ(B, W) Γ(B, B.basicOpen a) y := by
      rw [map_mul, mul_comm]; exact hs
    obtain ⟨⟨t, ⟨m, rfl⟩⟩, ht⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a)
      Γ(B, B.basicOpen a)).mp hloc
    refine ⟨m + k, ?_⟩
    have heq : a ^ (m + k) * x = a ^ m * y := by
      rw [pow_add, mul_assoc]; exact ht
    rw [heq]
    exact Ideal.mul_mem_left _ _ hyL
  · rintro ⟨N, hN⟩
    refine ⟨⟨⟨a ^ N * x, hN⟩, powMemPowers a N⟩, ?_⟩
    change algebraMap Γ(B, W) Γ(B, B.basicOpen a) x * algebraMap Γ(B, W) Γ(B, B.basicOpen a) (a ^ N) =
      algebraMap Γ(B, W) Γ(B, B.basicOpen a) (a ^ N * x)
    rw [map_mul, mul_comm]

/-- Covering half of the blowup chart theorem. -/
private lemma blowup_chart_cov {X B : Scheme.{0}} (π : B ⟶ X) (IZ : X.IdealSheafData)
    (hπ : IsBlowup π IZ) (U : X.affineOpens) :
    ∀ b ∈ π ⁻¹ᵁ U.1, ∃ (g : Γ(X, U)) (_ : g ∈ IZ.ideal U) (_ : g ≠ 0)
      (W : B.affineOpens) (hW : W.1 ≤ π ⁻¹ᵁ U.1),
      b ∈ W.1 ∧
      (π.appLE U.1 W.1 hW).hom g ∈ nonZeroDivisors Γ(B, W) ∧
      (IZ.comap π).ideal W = Ideal.span {(π.appLE U.1 W.1 hW).hom g} := by
  let I := IZ.ideal U
  intro b hb
  obtain ⟨W0, hbW0, e, he_nzd, he_gen⟩ := hπ.1 b
  obtain ⟨s, hs_le, hbs⟩ := W0.2.exists_basicOpen_le (V := π ⁻¹ᵁ U.1) ⟨b, hb⟩ hbW0
  let Wb : B.affineOpens := B.affineBasicOpen s
  have hs_le' : Wb.1 ≤ π ⁻¹ᵁ U.1 := hs_le
  let res : Γ(B, W0) →+* Γ(B, Wb) := (B.presheaf.map (homOfLE (B.basicOpen_le s)).op).hom
  have hWb_gen : (IZ.comap π).ideal Wb = Ideal.span {res e} := by
    rw [← (IZ.comap π).map_ideal_basicOpen W0 s, he_gen, Ideal.map_span, Set.image_singleton]
    rfl
  have hWb_nzd : res e ∈ nonZeroDivisors Γ(B, Wb) := nonZeroDivisors_basicOpen W0 s e he_nzd
  have he_mem : res e ∈ I.map (π.appLE U.1 Wb.1 hs_le').hom := by
    rw [← ideal_comap_affine IZ π U Wb hs_le', hWb_gen]
    exact Ideal.subset_span rfl
  have hspan_top : (⊤ : Ideal Γ(B, Wb)) ≤
      Ideal.span { u : Γ(B, Wb) | ∃ g ∈ I, (π.appLE U.1 Wb.1 hs_le').hom g = res e * u } := by
    rw [top_le_iff, Ideal.eq_top_iff_one]
    have hex_u : ∀ x ∈ I.map (π.appLE U.1 Wb.1 hs_le').hom,
        ∃ u ∈ Ideal.span { u : Γ(B, Wb) | ∃ g ∈ I, (π.appLE U.1 Wb.1 hs_le').hom g = res e * u },
          x = res e * u := by
      intro x hx
      refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, Ideal.zero_mem _, by simp⟩
        (fun y1 y2 _ _ ⟨u1, hu1, hy1⟩ ⟨u2, hu2, hy2⟩ ↦
          ⟨u1 + u2, Ideal.add_mem _ hu1 hu2, by rw [hy1, hy2, mul_add]⟩)
        (fun c y _ ⟨u, hu, hy⟩ ↦ ⟨c * u, Ideal.mul_mem_left _ c hu, by rw [hy]; ring⟩) hx
      obtain ⟨g, hgI, rfl⟩ := hy
      have hdiv : (π.appLE U.1 Wb.1 hs_le').hom g ∈ Ideal.span {res e} := by
        rw [← hWb_gen, ideal_comap_affine IZ π U Wb hs_le']
        exact Ideal.mem_map_of_mem _ hgI
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hdiv
      exact ⟨u, Ideal.subset_span ⟨g, hgI, hu⟩, hu⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := hex_u (res e) he_mem
    have hu1 : u = 1 :=
      sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp hWb_nzd) (u - 1) (by
        rw [mul_sub, mul_one, ← hu_eq, sub_self]))
    rwa [← hu1]
  have hex_b : ∃ u : Γ(B, Wb), (∃ g ∈ I, (π.appLE U.1 Wb.1 hs_le').hom g = res e * u) ∧
      b ∈ B.basicOpen u := by
    by_contra hall
    push Not at hall
    have hzero : b ∈ B.zeroLocus { u : Γ(B, Wb) | ∃ g ∈ I, (π.appLE U.1 Wb.1 hs_le').hom g = res e * u } := by
      simp [Scheme.zeroLocus]
      intro f x hx hfx
      exact hall f ⟨x, hx, hfx⟩
    have h1_mem : (1 : Γ(B, Wb)) ∈ Ideal.span { u : Γ(B, Wb) | ∃ g ∈ I, (π.appLE U.1 Wb.1 hs_le').hom g = res e * u } :=
      hspan_top Submodule.mem_top
    have hzero1 : b ∈ B.zeroLocus (Ideal.span { u : Γ(B, Wb) | ∃ g ∈ I, (π.appLE U.1 Wb.1 hs_le').hom g = res e * u } : Set Γ(B, Wb)) := by
      rwa [Scheme.zeroLocus_span]
    have h1_not : b ∉ B.basicOpen (1 : Γ(B, Wb)) := by
      simp [Scheme.zeroLocus] at hzero1
      exact hzero1 1 h1_mem
    rw [B.basicOpen_one] at h1_not
    exact h1_not hbs
  obtain ⟨u, ⟨g, hgI, hgu⟩, hbu⟩ := hex_b
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgu
    have hu0 : u = 0 := (mem_nonZeroDivisors_iff_left.mp hWb_nzd) u hgu.symm
    rw [hu0, B.basicOpen_zero] at hbu
    exact hbu
  let Wu : B.affineOpens := B.affineBasicOpen u
  have hWu_le : Wu.1 ≤ π ⁻¹ᵁ U.1 := le_trans (B.basicOpen_le u) hs_le'
  let resu : Γ(B, Wb) →+* Γ(B, Wu) := (B.presheaf.map (homOfLE (B.basicOpen_le u)).op).hom
  have hresu_u : IsUnit (resu u) := B.toRingedSpace.isUnit_res_basicOpen u
  have hgu_res : (π.appLE U.1 Wu.1 hWu_le).hom g = resu (res e) * resu u := by
    have hnat : π.appLE U.1 Wb.1 hs_le' ≫ B.presheaf.map (homOfLE (B.basicOpen_le u)).op =
        π.appLE U.1 Wu.1 hWu_le := Scheme.Hom.appLE_map π hs_le' (homOfLE (B.basicOpen_le u)).op
    have hnat_g := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat) g
    change resu ((π.appLE U.1 Wb.1 hs_le').hom g) = (π.appLE U.1 Wu.1 hWu_le).hom g at hnat_g
    rw [← hnat_g, hgu, map_mul]
  have hres_e_nzd : resu (res e) ∈ nonZeroDivisors Γ(B, Wu) := nonZeroDivisors_basicOpen Wb u (res e) hWb_nzd
  refine ⟨g, hgI, hg0, Wu, hWu_le, hbu, ?_, ?_⟩
  · rw [hgu_res]
    exact mul_mem hres_e_nzd hresu_u.mem_nonZeroDivisors
  · rw [← (IZ.comap π).map_ideal_basicOpen Wb u, hWb_gen, Ideal.map_span, Set.image_singleton, hgu_res]
    change Ideal.span {resu (res e)} = Ideal.span {resu (res e) * resu u}
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      obtain ⟨v, hv⟩ := hresu_u
      exact ⟨(v⁻¹ : (Γ(B, Wu))ˣ).val, by rw [mul_assoc, ← hv, Units.mul_inv, mul_one]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨resu u, rfl⟩

set_option maxHeartbeats 4000000 in
/-- Chart isomorphism half of the blowup chart theorem. -/
private lemma blowup_chart_iso {X B : Scheme.{0}} (π : B ⟶ X) (IZ : X.IdealSheafData)
    (hπ : IsBlowup π IZ) (U : X.affineOpens) [IsDomain Γ(X, U)]
    (g : Γ(X, U)) (hg : g ∈ IZ.ideal U) (hg0 : g ≠ 0) :
    ∃ (Vg : B.affineOpens) (hVg : Vg.1 ≤ π ⁻¹ᵁ U.1)
      (eg : blowupRing (IZ.ideal U) hg ≃+* Γ(B, Vg)),
      eg.toRingHom.comp (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) hg)) =
        (π.appLE U.1 Vg.1 hVg).hom ∧
      (IZ.comap π).ideal Vg = Ideal.span {(π.appLE U.1 Vg.1 hVg).hom g} ∧
      (∀ (W : B.affineOpens) (hW : W.1 ≤ π ⁻¹ᵁ U.1),
        (π.appLE U.1 W.1 hW).hom g ∈ nonZeroDivisors Γ(B, W) →
        (IZ.comap π).ideal W = Ideal.span {(π.appLE U.1 W.1 hW).hom g} →
        W.1 ≤ Vg.1) := by
  let R := Γ(X, U)
  let I := IZ.ideal U
  let Bg := blowupRing I hg
  let ιBg : CommRingCat.of R ⟶ CommRingCat.of Bg := CommRingCat.ofHom (algebraMap R Bg)
  let fg : Spec (.of Bg) ⟶ X := Spec.map ιBg ≫ U.2.fromSpec
  have hfg_pre : fg ⁻¹ᵁ U.1 = ⊤ := by
    rw [Scheme.Hom.comp_preimage, U.2.fromSpec_preimage_self]; rfl
  have hfg_app : fg.appLE U.1 ⊤ (le_of_eq hfg_pre.symm) =
      ιBg ≫ (Scheme.ΓSpecIso (.of Bg)).inv := by
    have h1 := Scheme.Hom.appLE_comp_appLE (Spec.map ιBg) U.2.fromSpec U.1 ⊤ ⊤
      (le_of_eq U.2.fromSpec_preimage_self.symm) le_top
    have h2 : U.2.fromSpec.appLE U.1 ⊤ (le_of_eq U.2.fromSpec_preimage_self.symm) =
        (Scheme.ΓSpecIso (.of R)).inv := by
      rw [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp]
      change (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.map (𝟙 _) = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    have h3 : (Spec.map ιBg).appLE ⊤ ⊤ le_top =
        (Scheme.ΓSpecIso (.of R)).hom ≫ ιBg ≫ (Scheme.ΓSpecIso (.of Bg)).inv := by
      have happ : (Spec.map ιBg).appLE ⊤ ⊤ le_top = (Spec.map ιBg).appTop := by
        simpa [Scheme.Hom.appTop] using Scheme.Hom.appLE_eq_app (Spec.map ιBg) (U := ⊤)
      rw [happ]
      have hnat := Scheme.ΓSpecIso_naturality ιBg
      rw [← cancel_mono (Scheme.ΓSpecIso (.of Bg)).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      exact hnat
    rw [← h1, h2, h3, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hfg_top_ideal : (IZ.comap fg).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (.of Bg)).inv.hom (algebraMap R Bg g)} := by
    have hcomap := ideal_comap_affine IZ fg U ⟨⊤, isAffineOpen_top _⟩ (le_of_eq hfg_pre.symm)
    have hmap_eq : I.map (fg.appLE U.1 ⊤ (le_of_eq hfg_pre.symm)).hom =
        (I.map (algebraMap R Bg)).map (Scheme.ΓSpecIso (.of Bg)).inv.hom := by
      have hhom : ∀ x : R, (fg.appLE U.1 ⊤ (le_of_eq hfg_pre.symm)).hom x =
          (Scheme.ΓSpecIso (.of Bg)).inv.hom (algebraMap R Bg x) := fun x ↦
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hfg_app) x
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, hhom]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)
      · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, Ideal.mem_comap, ← hhom]
        exact Ideal.mem_map_of_mem _ hx
    refine hcomap.trans (hmap_eq.trans ?_)
    rw [blowupRing_map_ideal I hg, Ideal.map_span, Set.image_singleton]
  have hfg_cartier : IsEffectiveCartierIdeal (IZ.comap fg) := by
    apply isEffectiveCartierIdeal_of_spec (IZ.comap fg)
      ((Scheme.ΓSpecIso (.of Bg)).inv.hom (algebraMap R Bg g))
    · have hgnzd := blowupRing_g_nonZeroDivisor I hg hg0
      let eIso : Bg ≃+* Γ(Spec (.of Bg), ⊤) := (Scheme.ΓSpecIso (.of Bg)).symm.commRingCatIsoToRingEquiv
      exact nonZeroDivisors_of_ringEquiv eIso hgnzd
    · exact hfg_top_ideal
  obtain ⟨φg, hφg_eq, _⟩ := hπ.2 (Spec (.of Bg)) fg hfg_cartier
  let Good := { W : B.affineOpens // ∃ hW : W.1 ≤ π ⁻¹ᵁ U.1,
    (π.appLE U.1 W.1 hW).hom g ∈ nonZeroDivisors Γ(B, W) ∧
    (IZ.comap π).ideal W = Ideal.span {(π.appLE U.1 W.1 hW).hom g} }
  let Vg_open : B.Opens := ⨆ W : Good, W.1.1
  have hVg_le : Vg_open ≤ π ⁻¹ᵁ U.1 := iSup_le fun W ↦ W.2.choose
  have hΨ_exists : ∀ W : Good, ∃ Ψ : W.1.1.toScheme ⟶ Spec (.of Bg),
      Ψ ≫ φg = W.1.1.ι ∧ Ψ ≫ fg = W.1.1.ι ≫ π := by
    intro W
    obtain ⟨hW, hgnzd, hgen⟩ := W.2
    have hI_le : I.map (π.appLE U.1 W.1.1 hW).hom ≤ Ideal.span {(π.appLE U.1 W.1.1 hW).hom g} := by
      rw [← ideal_comap_affine IZ π U W.1 hW, hgen]
    obtain ⟨ψ, hψ_comp, _⟩ := blowupRing_existsUnique_lift I hg hg0
      (π.appLE U.1 W.1.1 hW).hom hgnzd hI_le
    let Ψ : W.1.1.toScheme ⟶ Spec (.of Bg) := W.1.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ)
    have hΨ_fg : Ψ ≫ fg = W.1.1.ι ≫ π := by
      have h1 : Ψ ≫ fg = W.1.2.isoSpec.hom ≫
          Spec.map (π.appLE U.1 W.1.1 hW) ≫ U.2.fromSpec := by
        dsimp only [Ψ, fg]
        rw [Category.assoc, ← Category.assoc (Spec.map _), ← Spec.map_comp]
        congr 2
        exact congrArg Spec.map (CommRingCat.hom_ext hψ_comp)
      rw [h1]
      have hspec := U.2.SpecMap_appLE_fromSpec π W.1.2 hW
      have hfrom : W.1.2.isoSpec.hom ≫ W.1.2.fromSpec = W.1.1.ι := by
        simp [IsAffineOpen.fromSpec]
      rw [hspec, ← Category.assoc, hfrom]
    have hcart_W : IsEffectiveCartierIdeal (IZ.comap (W.1.1.ι ≫ π)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact isEffectiveCartierIdeal_comap_open W.1.1 (IZ.comap π) hπ.1
    have hΨ_φg : Ψ ≫ φg = W.1.1.ι := by
      have h1 : (Ψ ≫ φg) ≫ π = W.1.1.ι ≫ π := by rw [Category.assoc, hφg_eq, hΨ_fg]
      exact (hπ.2 W.1.1.toScheme (W.1.1.ι ≫ π) hcart_W).unique h1 rfl
    exact ⟨Ψ, hΨ_φg, hΨ_fg⟩
  choose Ψ_W hΨ_φg hΨ_fg using hΨ_exists
  let incl : ∀ W : Good, W.1.1.toScheme ⟶ Vg_open.toScheme := fun W ↦
    IsOpenImmersion.lift Vg_open.ι W.1.1.ι (by
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      exact le_iSup (fun W : Good ↦ W.1.1) W)
  have hincl_fac : ∀ W : Good, incl W ≫ Vg_open.ι = W.1.1.ι := fun W ↦
    IsOpenImmersion.lift_fac _ _ _
  have hincl_open : ∀ W : Good, IsOpenImmersion (incl W) := fun W ↦ by
    have : IsOpenImmersion (incl W ≫ Vg_open.ι) := by rw [hincl_fac]; infer_instance
    exact IsOpenImmersion.of_comp (incl W) Vg_open.ι
  let UW : Good → Vg_open.toScheme.Opens := fun W ↦ (incl W).opensRange
  have hUW_cov : TopologicalSpace.IsOpenCover UW := top_unique fun x _ ↦ by
    have hx : x.1 ∈ ⨆ W : Good, W.1.1 := x.2
    rw [TopologicalSpace.Opens.mem_iSup] at hx ⊢
    obtain ⟨W, hxW⟩ := hx
    refine ⟨W, ⟨x.1, hxW⟩, ?_⟩
    apply Vg_open.ι.isOpenEmbedding.injective
    change (incl W ≫ Vg_open.ι) ⟨x.1, hxW⟩ = Vg_open.ι x
    rw [hincl_fac]; rfl
  let 𝒰 : Vg_open.toScheme.OpenCover := Vg_open.toScheme.openCoverOfIsOpenCover UW hUW_cov
  let eW : ∀ W : Good, W.1.1.toScheme ≅ (UW W).toScheme := fun W ↦
    IsOpenImmersion.isoOfRangeEq (incl W) (UW W).ι (by simp [UW])
  have heW_fac : ∀ W : Good, (eW W).hom ≫ (UW W).ι = incl W := fun W ↦
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have heW_inv_fac : ∀ W : Good, (eW W).inv ≫ incl W = (UW W).ι := fun W ↦ by
    rw [← heW_fac W, Iso.inv_hom_id_assoc]
  let Ψ_U : ∀ W : 𝒰.I₀, (𝒰.X W) ⟶ Spec (.of Bg) := fun W ↦ (eW W).inv ≫ Ψ_W W
  have hagree : ∀ W1 W2 : 𝒰.I₀,
      pullback.fst (𝒰.f W1) (𝒰.f W2) ≫ Ψ_U W1 = pullback.snd (𝒰.f W1) (𝒰.f W2) ≫ Ψ_U W2 := by
    intro (W1 : Good) (W2 : Good)
    change pullback.fst (UW W1).ι (UW W2).ι ≫ (eW W1).inv ≫ Ψ_W W1 =
      pullback.snd (UW W1).ι (UW W2).ι ≫ (eW W2).inv ≫ Ψ_W W2
    let P := pullback (UW W1).ι (UW W2).ι
    let p1 : P ⟶ (UW W1).toScheme := pullback.fst (UW W1).ι (UW W2).ι
    let p2 : P ⟶ (UW W2).toScheme := pullback.snd (UW W1).ι (UW W2).ι
    let q1 : P ⟶ W1.1.1.toScheme := p1 ≫ (eW W1).inv
    let q2 : P ⟶ W2.1.1.toScheme := p2 ≫ (eW W2).inv
    have hcov : ∀ z : P, ∃ (D : P.Opens), z ∈ D ∧
        D.ι ≫ p1 ≫ (eW W1).inv ≫ Ψ_W W1 = D.ι ≫ p2 ≫ (eW W2).inv ≫ Ψ_W W2 := by
      intro z
      have hq1_fac : q1 ≫ W1.1.1.ι = p1 ≫ (UW W1).ι ≫ Vg_open.ι := by
        dsimp only [q1]; rw [← hincl_fac W1, Category.assoc, ← Category.assoc (eW W1).inv, heW_inv_fac W1]
      have hq2_fac : q2 ≫ W2.1.1.ι = p2 ≫ (UW W2).ι ≫ Vg_open.ι := by
        dsimp only [q2]; rw [← hincl_fac W2, Category.assoc, ← Category.assoc (eW W2).inv, heW_inv_fac W2]
      have hw : q1 ≫ W1.1.1.ι = q2 ≫ W2.1.1.ι := by
        rw [hq1_fac, hq2_fac, ← Category.assoc, ← Category.assoc]
        congr 1
        exact pullback.condition
      have hz2 : (q1 ≫ W1.1.1.ι) z ∈ W2.1.1 := by rw [hw]; exact (q2 z).2
      obtain ⟨t, ht_le, hzt⟩ := W1.1.2.exists_basicOpen_le (V := W2.1.1) ⟨(q1 ≫ W1.1.1.ι) z, hz2⟩ (q1 z).2
      let Dt : B.affineOpens := B.affineBasicOpen t
      have hDt_W1 : Dt.1 ≤ W1.1.1 := B.basicOpen_le t
      let j1 : Dt.1.toScheme ⟶ W1.1.1.toScheme := IsOpenImmersion.lift W1.1.1.ι Dt.1.ι (by
        rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; exact hDt_W1)
      let j2 : Dt.1.toScheme ⟶ W2.1.1.toScheme := IsOpenImmersion.lift W2.1.1.ι Dt.1.ι (by
        rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; exact ht_le)
      have hj12 : (j1 ≫ (eW W1).hom) ≫ (UW W1).ι = (j2 ≫ (eW W2).hom) ≫ (UW W2).ι := by
        rw [Category.assoc, Category.assoc, heW_fac, heW_fac, ← cancel_mono Vg_open.ι,
          Category.assoc, Category.assoc, hincl_fac, hincl_fac,
          IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
      let jP : Dt.1.toScheme ⟶ P := pullback.lift (j1 ≫ (eW W1).hom) (j2 ≫ (eW W2).hom) hj12
      have hjP_open : IsOpenImmersion jP := by
        have : IsOpenImmersion (jP ≫ p1) := by
          dsimp only [jP, p1]
          rw [pullback.lift_fst]
          have : IsOpenImmersion (j1 ≫ W1.1.1.ι) := by rw [IsOpenImmersion.lift_fac]; infer_instance
          have : IsOpenImmersion j1 := IsOpenImmersion.of_comp j1 W1.1.1.ι
          infer_instance
        exact IsOpenImmersion.of_comp jP p1
      let D : P.Opens := jP.opensRange
      have hzD : z ∈ D := by
        refine ⟨⟨(q1 ≫ W1.1.1.ι) z, hzt⟩, ?_⟩
        apply p1.isOpenEmbedding.injective
        apply (eW W1).inv.isOpenEmbedding.injective
        apply W1.1.1.ι.isOpenEmbedding.injective
        change (jP ≫ p1 ≫ (eW W1).inv ≫ W1.1.1.ι) _ = (q1 ≫ W1.1.1.ι) z
        dsimp only [jP, p1]
        rw [← Category.assoc, ← Category.assoc, pullback.lift_fst,
          Category.assoc j1, Iso.hom_inv_id, Category.comp_id, IsOpenImmersion.lift_fac]; rfl
      have heq_j : j1 ≫ Ψ_W W1 = j2 ≫ Ψ_W W2 := by
        have hDt_U : Dt.1 ≤ π ⁻¹ᵁ U.1 := le_trans hDt_W1 W1.2.choose
        have hnat_Dt : π.appLE U.1 W1.1.1 W1.2.choose ≫ B.presheaf.map (homOfLE hDt_W1).op =
            π.appLE U.1 Dt.1 hDt_U := Scheme.Hom.appLE_map π W1.2.choose (homOfLE hDt_W1).op
        have hgnzd_Dt : (π.appLE U.1 Dt.1 hDt_U).hom g ∈ nonZeroDivisors Γ(B, Dt) := by
          rw [← hnat_Dt]
          exact nonZeroDivisors_basicOpen W1.1 t _ W1.2.choose_spec.1
        have hI_Dt : I.map (π.appLE U.1 Dt.1 hDt_U).hom ≤ Ideal.span {(π.appLE U.1 Dt.1 hDt_U).hom g} := by
          rw [← ideal_comap_affine IZ π U Dt hDt_U, ← (IZ.comap π).map_ideal_basicOpen W1.1 t,
            W1.2.choose_spec.2, Ideal.map_span, Set.image_singleton, ← hnat_Dt]
          rfl
        have hfg1 : (j1 ≫ Ψ_W W1) ≫ fg = Dt.1.ι ≫ π := by
          rw [Category.assoc, hΨ_fg W1, ← Category.assoc, IsOpenImmersion.lift_fac]
        have hfg2 : (j2 ≫ Ψ_W W2) ≫ fg = Dt.1.ι ≫ π := by
          rw [Category.assoc, hΨ_fg W2, ← Category.assoc, IsOpenImmersion.lift_fac]
        have hfrom_mono : Mono U.2.fromSpec := by
          dsimp only [IsAffineOpen.fromSpec]
          infer_instance
        rw [← cancel_epi Dt.2.isoSpec.inv]
        have hring1 : (Spec.preimage (Dt.2.isoSpec.inv ≫ j1 ≫ Ψ_W W1)).hom.comp (algebraMap R Bg) =
            (π.appLE U.1 Dt.1 hDt_U).hom := by
          have hspec_eq : Spec.map (ιBg ≫ Spec.preimage (Dt.2.isoSpec.inv ≫ j1 ≫ Ψ_W W1)) ≫ U.2.fromSpec =
              Dt.2.isoSpec.inv ≫ Dt.1.ι ≫ π := by
            rw [Spec.map_comp, Category.assoc, Spec.map_preimage, Category.assoc, hfg1]
          have hspec_eq2 : Spec.map (π.appLE U.1 Dt.1 hDt_U) ≫ U.2.fromSpec =
              Dt.2.isoSpec.inv ≫ Dt.1.ι ≫ π := by
            simpa [IsAffineOpen.fromSpec] using U.2.SpecMap_appLE_fromSpec π Dt.2 hDt_U
          have hmap_eq : Spec.map (ιBg ≫ Spec.preimage (Dt.2.isoSpec.inv ≫ j1 ≫ Ψ_W W1)) =
              Spec.map (π.appLE U.1 Dt.1 hDt_U) :=
            (cancel_mono U.2.fromSpec).mp (hspec_eq.trans hspec_eq2.symm)
          exact congrArg CommRingCat.Hom.hom (Spec.map_injective hmap_eq)
        have hring2 : (Spec.preimage (Dt.2.isoSpec.inv ≫ j2 ≫ Ψ_W W2)).hom.comp (algebraMap R Bg) =
            (π.appLE U.1 Dt.1 hDt_U).hom := by
          have hspec_eq : Spec.map (ιBg ≫ Spec.preimage (Dt.2.isoSpec.inv ≫ j2 ≫ Ψ_W W2)) ≫ U.2.fromSpec =
              Dt.2.isoSpec.inv ≫ Dt.1.ι ≫ π := by
            rw [Spec.map_comp, Category.assoc, Spec.map_preimage, Category.assoc, hfg2]
          have hspec_eq2 : Spec.map (π.appLE U.1 Dt.1 hDt_U) ≫ U.2.fromSpec =
              Dt.2.isoSpec.inv ≫ Dt.1.ι ≫ π := by
            simpa [IsAffineOpen.fromSpec] using U.2.SpecMap_appLE_fromSpec π Dt.2 hDt_U
          have hmap_eq : Spec.map (ιBg ≫ Spec.preimage (Dt.2.isoSpec.inv ≫ j2 ≫ Ψ_W W2)) =
              Spec.map (π.appLE U.1 Dt.1 hDt_U) :=
            (cancel_mono U.2.fromSpec).mp (hspec_eq.trans hspec_eq2.symm)
          exact congrArg CommRingCat.Hom.hom (Spec.map_injective hmap_eq)
        have huniq := (blowupRing_existsUnique_lift I hg hg0 (π.appLE U.1 Dt.1 hDt_U).hom
          hgnzd_Dt hI_Dt).unique hring1 hring2
        have hhom : Spec.preimage (Dt.2.isoSpec.inv ≫ j1 ≫ Ψ_W W1) =
            Spec.preimage (Dt.2.isoSpec.inv ≫ j2 ≫ Ψ_W W2) := CommRingCat.hom_ext huniq
        have := congrArg Spec.map hhom
        simpa only [Spec.map_preimage] using this
      refine ⟨D, hzD, ?_⟩
      let ePD := IsOpenImmersion.isoOfRangeEq jP D.ι (by simp [D])
      have hePD : ePD.hom ≫ D.ι = jP := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      rw [← cancel_epi ePD.hom]
      simp only [← Category.assoc, hePD]
      dsimp only [jP, p1, p2]
      rw [pullback.lift_fst, pullback.lift_snd]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact heq_j
    choose D hzD hD_eq using hcov
    let 𝒱 : P.OpenCover := P.openCoverOfIsOpenCover D
      (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hzD z⟩)
    exact 𝒱.hom_ext _ _ fun z ↦ hD_eq z
  let Ψg : Vg_open.toScheme ⟶ Spec (.of Bg) := 𝒰.glueMorphisms Ψ_U hagree
  have hΨg_φg : Ψg ≫ φg = Vg_open.ι := by
    apply 𝒰.hom_ext
    intro W
    dsimp only [Ψg]
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms]
    let W' : Good := W
    change ((eW W').inv ≫ Ψ_W W') ≫ φg = (UW W').ι ≫ Vg_open.ι
    rw [Category.assoc, hΨ_φg W', ← hincl_fac W', ← Category.assoc, heW_inv_fac W']
  have hrange : Set.range φg ⊆ Set.range Vg_open.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hbz : φg z ∈ π ⁻¹ᵁ U.1 := by
      change (φg ≫ π) z ∈ U.1
      rw [hφg_eq]
      change z ∈ fg ⁻¹ᵁ U.1
      rw [hfg_pre]; trivial
    obtain ⟨W0, hbW0, e, he_nzd, he_gen⟩ := hπ.1 (φg z)
    obtain ⟨s, hs_le, hbs⟩ := W0.2.exists_basicOpen_le (V := π ⁻¹ᵁ U.1) ⟨φg z, hbz⟩ hbW0
    let Wb : B.affineOpens := B.affineBasicOpen s
    have hs_le' : Wb.1 ≤ π ⁻¹ᵁ U.1 := hs_le
    let rese : Γ(B, Wb) := (B.presheaf.map (homOfLE (B.basicOpen_le s)).op).hom e
    have hrese_nzd : rese ∈ nonZeroDivisors Γ(B, Wb) := nonZeroDivisors_basicOpen W0 s e he_nzd
    have hWb_gen : (IZ.comap π).ideal Wb = Ideal.span {rese} := by
      rw [← (IZ.comap π).map_ideal_basicOpen W0 s, he_gen, Ideal.map_span, Set.image_singleton]
      rfl
    have hg_mem : (π.appLE U.1 Wb.1 hs_le').hom g ∈ Ideal.span {rese} := by
      rw [← hWb_gen, ideal_comap_affine IZ π U Wb hs_le']
      exact Ideal.mem_map_of_mem _ hg
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hg_mem
    have hzu : φg z ∈ B.basicOpen u := by
      obtain ⟨t, ht_le, hzt⟩ := (isAffineOpen_top (Spec (.of Bg))).exists_basicOpen_le
        (V := φg ⁻¹ᵁ Wb.1) ⟨z, hbs⟩ trivial
      let Dt : (Spec (.of Bg)).affineOpens := (Spec (.of Bg)).affineBasicOpen (U := ⟨⊤, isAffineOpen_top _⟩) t
      have ht_le' : Dt.1 ≤ φg ⁻¹ᵁ Wb.1 := ht_le
      have hDt_fg : Dt.1 ≤ fg ⁻¹ᵁ U.1 := by rw [hfg_pre]; exact le_top
      have hspan_eq : Ideal.span {(fg.appLE U.1 Dt.1 hDt_fg).hom g} =
          Ideal.span {(φg.appLE Wb.1 Dt.1 ht_le').hom rese} := by
        have hLHS : (IZ.comap fg).ideal Dt = Ideal.span {(fg.appLE U.1 Dt.1 hDt_fg).hom g} := by
          have hmap_Dt : (IZ.comap fg).ideal Dt =
              (Ideal.span {(Scheme.ΓSpecIso (.of Bg)).inv.hom (algebraMap R Bg g)}).map
                ((Spec (.of Bg)).presheaf.map (homOfLE ((Spec (.of Bg)).basicOpen_le t)).op).hom :=
            ((IZ.comap fg).map_ideal_basicOpen ⟨⊤, isAffineOpen_top _⟩ t).symm.trans
              (congrArg (Ideal.map _) hfg_top_ideal)
          refine hmap_Dt.trans ?_
          rw [Ideal.map_span, Set.image_singleton]
          have h1 : fg.appLE U.1 ⊤ (le_of_eq hfg_pre.symm) ≫
              (Spec (.of Bg)).presheaf.map (homOfLE ((Spec (.of Bg)).basicOpen_le t)).op =
              fg.appLE U.1 Dt.1 hDt_fg := Scheme.Hom.appLE_map _ _ _
          have h1g := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) g
          have hfg_g : (fg.appLE U.1 ⊤ (le_of_eq hfg_pre.symm)).hom g =
              (Scheme.ΓSpecIso (.of Bg)).inv.hom (algebraMap R Bg g) :=
            DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hfg_app) g
          have h1g' : ((Spec (.of Bg)).presheaf.map (homOfLE ((Spec (.of Bg)).basicOpen_le t)).op).hom
              ((Scheme.ΓSpecIso (.of Bg)).inv.hom (algebraMap R Bg g)) =
              (fg.appLE U.1 Dt.1 hDt_fg).hom g := by
            rw [← hfg_g]; exact h1g
          exact congrArg (fun x ↦ Ideal.span {x}) h1g'
        have hRHS : (IZ.comap fg).ideal Dt = Ideal.span {(φg.appLE Wb.1 Dt.1 ht_le').hom rese} := by
          have h1 : (IZ.comap fg).ideal Dt = (IZ.comap (φg ≫ π)).ideal Dt :=
            congrArg (fun m ↦ (IZ.comap m).ideal Dt) hφg_eq.symm
          have h2 : (IZ.comap (φg ≫ π)).ideal Dt = ((IZ.comap π).comap φg).ideal Dt :=
            congrArg (fun K ↦ K.ideal Dt) (Scheme.IdealSheafData.comap_comp IZ φg π)
          refine h1.trans (h2.trans ?_)
          rw [ideal_comap_affine (IZ.comap π) φg Wb Dt ht_le', hWb_gen, Ideal.map_span, Set.image_singleton]
        exact hLHS.symm.trans hRHS
      have hmul_D : (fg.appLE U.1 Dt.1 hDt_fg).hom g =
          (φg.appLE Wb.1 Dt.1 ht_le').hom rese * (φg.appLE Wb.1 Dt.1 ht_le').hom u := by
        rw [← map_mul, ← hu]
        change (fg.appLE U.1 Dt.1 hDt_fg).hom g = ((π.appLE U.1 Wb.1 hs_le') ≫ (φg.appLE Wb.1 Dt.1 ht_le')).hom g
        rw [Scheme.Hom.appLE_comp_appLE]
        have happ_eq : fg.appLE U.1 Dt.1 hDt_fg =
            (φg ≫ π).appLE U.1 Dt.1 (by rw [hφg_eq]; exact hDt_fg) := by
          generalize fg = fg' at hφg_eq hDt_fg ⊢
          subst hφg_eq; rfl
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom happ_eq) g
      have hdiv_e : (φg.appLE Wb.1 Dt.1 ht_le').hom rese ∈ Ideal.span {(fg.appLE U.1 Dt.1 hDt_fg).hom g} := by
        rw [hspan_eq]; exact Ideal.subset_span rfl
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hdiv_e
      have hgD_nzd : (fg.appLE U.1 Dt.1 hDt_fg).hom g ∈ nonZeroDivisors Γ(Spec (.of Bg), Dt) := by
        have h1 : fg.appLE U.1 ⊤ (le_of_eq hfg_pre.symm) ≫
            (Spec (.of Bg)).presheaf.map (homOfLE ((Spec (.of Bg)).basicOpen_le t)).op =
            fg.appLE U.1 Dt.1 hDt_fg := Scheme.Hom.appLE_map _ _ _
        rw [← h1]
        apply nonZeroDivisors_basicOpen ⟨⊤, isAffineOpen_top _⟩ t
        rw [hfg_app]
        have hgnzd := blowupRing_g_nonZeroDivisor I hg hg0
        let eIso : Bg ≃+* Γ(Spec (.of Bg), ⊤) := (Scheme.ΓSpecIso (.of Bg)).symm.commRingCatIsoToRingEquiv
        exact nonZeroDivisors_of_ringEquiv eIso hgnzd
      have hvu : v * (φg.appLE Wb.1 Dt.1 ht_le').hom u = 1 := by
        apply sub_eq_zero.mp
        apply (mem_nonZeroDivisors_iff_left.mp hgD_nzd)
        rw [mul_sub, mul_one, ← mul_assoc, ← hv, ← hmul_D, sub_self]
      have hz_basic : z ∈ (Spec (.of Bg)).basicOpen ((φg.appLE Wb.1 Dt.1 ht_le').hom u) := by
        have h1 : z ∈ (Spec (.of Bg)).basicOpen (1 : Γ(Spec (.of Bg), Dt)) := by
          rw [(Spec (.of Bg)).basicOpen_one]; exact hzt
        rw [← hvu, (Spec (.of Bg)).basicOpen_mul] at h1
        exact h1.2
      have hpre_u : φg ⁻¹ᵁ B.basicOpen u ⊓ Dt.1 =
          (Spec (.of Bg)).basicOpen ((φg.appLE Wb.1 Dt.1 ht_le').hom u) := by
        rw [Scheme.Hom.preimage_basicOpen, Scheme.Hom.appLE, CommRingCat.hom_comp,
          RingHom.comp_apply, Scheme.basicOpen_res]
        exact inf_comm _ _
      have hmem : z ∈ φg ⁻¹ᵁ B.basicOpen u ⊓ Dt.1 := hpre_u.symm ▸ hz_basic
      exact hmem.1
    let Wu : B.affineOpens := B.affineBasicOpen u
    have hWu_le : Wu.1 ≤ π ⁻¹ᵁ U.1 := le_trans (B.basicOpen_le u) hs_le'
    let resu : Γ(B, Wb) →+* Γ(B, Wu) := (B.presheaf.map (homOfLE (B.basicOpen_le u)).op).hom
    have hresu_u : IsUnit (resu u) := B.toRingedSpace.isUnit_res_basicOpen u
    have hgu_res : (π.appLE U.1 Wu.1 hWu_le).hom g = resu rese * resu u := by
      have hnat : π.appLE U.1 Wb.1 hs_le' ≫ B.presheaf.map (homOfLE (B.basicOpen_le u)).op =
          π.appLE U.1 Wu.1 hWu_le := Scheme.Hom.appLE_map π hs_le' (homOfLE (B.basicOpen_le u)).op
      have hnat_g := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat) g
      change resu ((π.appLE U.1 Wb.1 hs_le').hom g) = (π.appLE U.1 Wu.1 hWu_le).hom g at hnat_g
      rw [← hnat_g, hu, map_mul]
    have hres_e_nzd : resu rese ∈ nonZeroDivisors Γ(B, Wu) := nonZeroDivisors_basicOpen Wb u rese hrese_nzd
    have hWu_good : ∃ hW : Wu.1 ≤ π ⁻¹ᵁ U.1,
        (π.appLE U.1 Wu.1 hW).hom g ∈ nonZeroDivisors Γ(B, Wu) ∧
        (IZ.comap π).ideal Wu = Ideal.span {(π.appLE U.1 Wu.1 hW).hom g} := by
      refine ⟨hWu_le, ?_, ?_⟩
      · rw [hgu_res]; exact mul_mem hres_e_nzd hresu_u.mem_nonZeroDivisors
      · rw [← (IZ.comap π).map_ideal_basicOpen Wb u, hWb_gen, Ideal.map_span, Set.image_singleton, hgu_res]
        change Ideal.span {resu rese} = Ideal.span {resu rese * resu u}
        apply le_antisymm
        · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
          obtain ⟨v, hv⟩ := hresu_u
          exact ⟨(v⁻¹ : (Γ(B, Wu))ˣ).val, by rw [mul_assoc, ← hv, Units.mul_inv, mul_one]⟩
        · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
          exact ⟨resu u, rfl⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨Wu, hWu_good⟩, hzu⟩
  let Φg : Spec (.of Bg) ⟶ Vg_open.toScheme := IsOpenImmersion.lift Vg_open.ι φg hrange
  have hΦg_fac : Φg ≫ Vg_open.ι = φg := IsOpenImmersion.lift_fac _ _ _
  have hΨΦ : Ψg ≫ Φg = 𝟙 Vg_open.toScheme := by
    rw [← cancel_mono Vg_open.ι, Category.assoc, hΦg_fac, hΨg_φg, Category.id_comp]
  have hΦΨ : Φg ≫ Ψg = 𝟙 (Spec (.of Bg)) := by
    have hfg_comm : (Φg ≫ Ψg) ≫ fg = fg := by
      have h1 : Ψg ≫ fg = Vg_open.ι ≫ π := by rw [← hφg_eq, ← Category.assoc, hΨg_φg]
      rw [Category.assoc, h1, ← Category.assoc, hΦg_fac, hφg_eq]
    have hring : (Spec.preimage (Φg ≫ Ψg)).hom.comp (algebraMap R Bg) = algebraMap R Bg := by
      have hmap : Spec.map (ιBg ≫ Spec.preimage (Φg ≫ Ψg)) ≫ U.2.fromSpec =
          Spec.map ιBg ≫ U.2.fromSpec := by
        rw [Spec.map_comp, Category.assoc, Spec.map_preimage]
        exact hfg_comm
      have : Mono U.2.fromSpec := by dsimp only [IsAffineOpen.fromSpec]; infer_instance
      have h2 : Spec.map (ιBg ≫ Spec.preimage (Φg ≫ Ψg)) = Spec.map ιBg :=
        (cancel_mono U.2.fromSpec).mp hmap
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
    have hgnzd := blowupRing_g_nonZeroDivisor I hg hg0
    have hI_Bg : I.map (algebraMap R Bg) ≤ Ideal.span {algebraMap R Bg g} :=
      le_of_eq (blowupRing_map_ideal I hg)
    have hid := (blowupRing_existsUnique_lift I hg hg0 (algebraMap R Bg) hgnzd hI_Bg).unique
      hring (RingHom.id_comp _)
    have hpre : Spec.preimage (Φg ≫ Ψg) = 𝟙 (CommRingCat.of Bg) := CommRingCat.hom_ext hid
    have := congrArg Spec.map hpre
    simpa only [Spec.map_preimage, Spec.map_id] using this
  have : IsIso Φg := ⟨Ψg, hΦΨ, hΨΦ⟩
  have : IsIso Ψg := ⟨Φg, hΨΦ, hΦΨ⟩
  have hVg_aff : IsAffineOpen Vg_open := IsAffine.of_isIso Ψg
  let Vg : B.affineOpens := ⟨Vg_open, hVg_aff⟩
  have hIso_top : IsIso (Vg_open.ι.app Vg_open) := by
    have hIm : Vg_open.ι ''ᵁ (Vg_open.ι ⁻¹ᵁ Vg_open) = Vg_open := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_idem]
    have hcomp : Vg_open.ι.app Vg_open ≫ (Vg_open.ι.appIso (Vg_open.ι ⁻¹ᵁ Vg_open)).inv =
        B.presheaf.map (homOfLE (Set.image_preimage_subset Vg_open.ι Vg_open.1)).op :=
      Vg_open.ι.app_appIso_inv _
    have heq : Vg_open.ι.app Vg_open =
        B.presheaf.map (eqToHom hIm).op ≫ (Vg_open.ι.appIso (Vg_open.ι ⁻¹ᵁ Vg_open)).hom := by
      rw [← cancel_mono (Vg_open.ι.appIso (Vg_open.ι ⁻¹ᵁ Vg_open)).inv, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, hcomp]
      congr 1
    rw [heq]; infer_instance
  have hpre_φg : ⊤ ≤ φg ⁻¹ᵁ Vg_open := fun z _ ↦ by
    change φg z ∈ Vg_open
    rw [← hΦg_fac]; exact (Φg z).2
  have hIso_φg : IsIso (φg.appLE Vg_open ⊤ hpre_φg) := by
    have h1 : Vg_open.ι ⁻¹ᵁ Vg_open = ⊤ := by ext x; simp
    have hpre_Φg : ⊤ ≤ Φg ⁻¹ᵁ (Vg_open.ι ⁻¹ᵁ Vg_open) := fun z _ ↦ (Φg z).2
    have hfac : Vg_open.ι.app Vg_open ≫ Φg.appLE (Vg_open.ι ⁻¹ᵁ Vg_open) ⊤ hpre_Φg =
        φg.appLE Vg_open ⊤ hpre_φg := by
      rw [← Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_comp_appLE]
      congr 2
    rw [← hfac]
    have hIso_appTop : IsIso Φg.appTop := by
      refine ⟨Ψg.appTop, ?_, ?_⟩
      · rw [← Scheme.Hom.comp_appTop, hΨΦ, Scheme.Hom.id_appTop]
      · rw [← Scheme.Hom.comp_appTop, hΦΨ, Scheme.Hom.id_appTop]
    have hIso2 : IsIso (Φg.appLE (Vg_open.ι ⁻¹ᵁ Vg_open) ⊤ hpre_Φg) := by
      have heq : Φg.appLE (Vg_open.ι ⁻¹ᵁ Vg_open) ⊤ hpre_Φg =
          Vg_open.toScheme.presheaf.map (eqToHom h1.symm).op ≫ Φg.appTop :=
        (Φg.map_appLE (le_rfl : (⊤ : (Spec (.of Bg)).Opens) ≤ Φg ⁻¹ᵁ ⊤) (eqToHom h1.symm).op).symm
      rw [heq]; infer_instance
    infer_instance
  let isoΓ : Γ(B, Vg) ≅ CommRingCat.of Bg :=
    asIso (φg.appLE Vg_open ⊤ hpre_φg) ≪≫ Scheme.ΓSpecIso (.of Bg)
  let eg : Bg ≃+* Γ(B, Vg) := isoΓ.symm.commRingCatIsoToRingEquiv
  have heg_comp : eg.toRingHom.comp (algebraMap R Bg) = (π.appLE U.1 Vg.1 hVg_le).hom := by
    have hcompat : π.appLE U.1 Vg.1 hVg_le ≫ isoΓ.hom = ιBg := by
      dsimp only [isoΓ, Iso.trans_hom, asIso_hom]
      rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE]
      have h1 : fg.appLE U.1 ⊤ (le_of_eq hfg_pre.symm) ≫ (Scheme.ΓSpecIso (.of Bg)).hom = ιBg := by
        rw [hfg_app, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      convert h1 using 2
      generalize fg = fg' at hφg_eq hfg_pre ⊢
      subst hφg_eq; rfl
    ext r
    change isoΓ.inv.hom (ιBg.hom r) = (π.appLE U.1 Vg.1 hVg_le).hom r
    rw [← hcompat]
    change (π.appLE U.1 Vg.1 hVg_le ≫ isoΓ.hom ≫ isoΓ.inv).hom r = _
    rw [Iso.hom_inv_id, Category.comp_id]
  refine ⟨Vg, hVg_le, eg, heg_comp, ?_, fun W hW hgnzd hgen ↦ le_iSup (fun W : Good ↦ W.1.1) ⟨W, hW, hgnzd, hgen⟩⟩
  rw [ideal_comap_affine IZ π U Vg hVg_le, ← heg_comp, ← Ideal.map_map,
    blowupRing_map_ideal, Ideal.map_span, Set.image_singleton]
  rfl


-- ============================================================================
-- Module 4C - Final assembly of Parts (1), (2), and (3)
-- ============================================================================

private lemma integral_inter_nonempty {X : Scheme} [hX : IsIntegral X]
    {U V : X.Opens} (hU : Nonempty U) (hV : Nonempty V) : Nonempty (U ⊓ V : X.Opens) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hUV_ne : Nonempty (U ⊔ V : X.Opens) := ⟨⟨hU.some.1, Or.inl hU.some.2⟩⟩
  have : IsDomain Γ(X, U ⊔ V) := hX.component_integral (U ⊔ V)
  let cov : Fin 2 → X.Opens := ![U, V]
  have hle_cov : U ⊔ V ≤ ⨆ i : Fin 2, cov i := by
    intro x hx
    rw [TopologicalSpace.Opens.mem_iSup]
    rcases hx with hxU | hxV
    · exact ⟨0, hxU⟩
    · exact ⟨1, hxV⟩
  have hbot : U ⊓ V = ⊥ := by
    ext x
    change x ∈ U ⊓ V ↔ False
    simp only [iff_false]
    intro hx
    exact h.false ⟨x, hx⟩
  have hglue : ∀ (a : Γ(X, U)) (b : Γ(X, V)), ∃ s : Γ(X, U ⊔ V),
      (X.presheaf.map (homOfLE le_sup_left).op).hom s = a ∧
      (X.presheaf.map (homOfLE le_sup_right).op).hom s = b := by
    intro a b
    let sf : ∀ i : Fin 2, Γ(X, cov i) := fun i ↦ match i with | 0 => a | 1 => b
    have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.obj cov sf := by
      intro i j
      change (X.presheaf.map (homOfLE (inf_le_left : cov i ⊓ cov j ≤ cov i)).op).hom (sf i) =
        (X.presheaf.map (homOfLE (inf_le_right : cov i ⊓ cov j ≤ cov j)).op).hom (sf j)
      fin_cases i <;> fin_cases j
      · rfl
      · have hsub : Subsingleton Γ(X, cov 0 ⊓ cov 1) := by
          change Subsingleton Γ(X, U ⊓ V); rw [hbot]; exact subsingleton_gamma_bot X
        exact @Subsingleton.elim _ hsub _ _
      · have hsub : Subsingleton Γ(X, cov 1 ⊓ cov 0) := by
          change Subsingleton Γ(X, V ⊓ U); rw [inf_comm, hbot]; exact subsingleton_gamma_bot X
        exact @Subsingleton.elim _ hsub _ _
      · rfl
    obtain ⟨s, hs, _⟩ := X.sheaf.existsUnique_gluing' cov (U ⊔ V)
      (fun i ↦ homOfLE (by fin_cases i; exact le_sup_left; exact le_sup_right))
      hle_cov sf hcomp
    exact ⟨s, hs 0, hs 1⟩
  obtain ⟨s1, hs1U, hs1V⟩ := hglue 1 0
  obtain ⟨s2, hs2U, hs2V⟩ := hglue 0 1
  have : IsDomain Γ(X, U) := hX.component_integral U
  have : IsDomain Γ(X, V) := hX.component_integral V
  have hs1_ne : s1 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs1U
    exact zero_ne_one hs1U
  have hs2_ne : s2 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs2V
    exact zero_ne_one hs2V
  have hprod0 : s1 * s2 = 0 := by
    apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf cov (U ⊔ V)
      (fun i ↦ homOfLE (by fin_cases i; exact le_sup_left; exact le_sup_right))
      hle_cov
    intro i
    change (X.presheaf.map (homOfLE _).op).hom (s1 * s2) =
      (X.presheaf.map (homOfLE _).op).hom 0
    rw [map_mul, map_zero]
    fin_cases i
    · change (X.presheaf.map (homOfLE le_sup_left).op).hom s1 *
        (X.presheaf.map (homOfLE le_sup_left).op).hom s2 = 0
      rw [hs1U, hs2U, mul_zero]
    · change (X.presheaf.map (homOfLE le_sup_right).op).hom s1 *
        (X.presheaf.map (homOfLE le_sup_right).op).hom s2 = 0
      rw [hs1V, hs2V, zero_mul]
  exact mul_ne_zero hs1_ne hs2_ne hprod0

private lemma smooth_complex_algebra {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) (hs : Smooth s)
    (U : X.affineOpens) :
    let φ : ℂ →+* Γ(X, U) := (s.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
    letI : Algebra ℂ Γ(X, U) := φ.toAlgebra
    Algebra.Smooth ℂ Γ(X, U) := by
  intro φ
  have hsm : (s.appLE ⊤ U.1 le_top).hom.Smooth := hs.smooth_appLE (isAffineOpen_top _) U.2 le_top
  let e : ℂ ≃+* Γ(Spec (.of ℂ), ⊤) := (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv
  have he_sm : e.toRingHom.Smooth := RingHom.Smooth.of_bijective e.bijective
  exact RingHom.Smooth.comp he_sm hsm

private noncomputable def blowupRingToFrac {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) {g : R} (hg : g ∈ I) (hg0 : g ≠ 0) :
    blowupRing I hg →+* FractionRing R :=
  (IsLocalization.lift (M := Submonoid.powers g) (S := Localization.Away g)
    (g := algebraMap R (FractionRing R))
    (fun y ↦ by
      obtain ⟨k, hk⟩ := y.2
      rw [← hk]
      exact IsLocalization.map_units (FractionRing R)
        ⟨g ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hg0)⟩)).comp
    (blowupRing I hg).val.toRingHom

private lemma blowupRingToFrac_algebraMap {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) {g : R} (hg : g ∈ I) (hg0 : g ≠ 0) (a : R) :
    blowupRingToFrac I hg hg0 (algebraMap R (blowupRing I hg) a) = algebraMap R (FractionRing R) a :=
  IsLocalization.lift_eq _ a

private lemma blowupRing_toFrac_injective {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) {g : R} (hg : g ∈ I) (hg0 : g ≠ 0) :
    Function.Injective (blowupRingToFrac I hg hg0) := by
  intro x1 x2 h
  apply Subtype.ext
  obtain ⟨k1, c1, _, hx1⟩ := x1.2
  obtain ⟨k2, c2, _, hx2⟩ := x2.2
  have hto : ∀ a : R, blowupRingToFrac I hg hg0 (algebraMap R (blowupRing I hg) a) = algebraMap R (FractionRing R) a :=
    fun a ↦ IsLocalization.lift_eq _ a
  have h1 : algebraMap R (FractionRing R) (g ^ k1) * blowupRingToFrac I hg hg0 x1 = algebraMap R (FractionRing R) c1 := by
    have hmul : (algebraMap R (blowupRing I hg) g) ^ k1 * x1 = algebraMap R (blowupRing I hg) c1 := by
      apply Subtype.ext
      change (algebraMap R (Localization.Away g) g) ^ k1 * x1.1 = _
      rw [hx1, ← map_pow]
      exact IsLocalization.mk'_spec' (Localization.Away g) c1 (powMemPowers g k1)
    have hc := congrArg (blowupRingToFrac I hg hg0) hmul
    rw [map_mul, map_pow, hto, hto, ← map_pow] at hc
    exact hc
  have h2 : algebraMap R (FractionRing R) (g ^ k2) * blowupRingToFrac I hg hg0 x2 = algebraMap R (FractionRing R) c2 := by
    have hmul : (algebraMap R (blowupRing I hg) g) ^ k2 * x2 = algebraMap R (blowupRing I hg) c2 := by
      apply Subtype.ext
      change (algebraMap R (Localization.Away g) g) ^ k2 * x2.1 = _
      rw [hx2, ← map_pow]
      exact IsLocalization.mk'_spec' (Localization.Away g) c2 (powMemPowers g k2)
    have hc := congrArg (blowupRingToFrac I hg hg0) hmul
    rw [map_mul, map_pow, hto, hto, ← map_pow] at hc
    exact hc
  have hR : g ^ k2 * c1 = g ^ k1 * c2 := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_mul, ← h1, ← h2, h]; ring
  rw [hx1, hx2, IsLocalization.mk'_eq_iff_eq]
  have : algebraMap R (Localization.Away g) (g ^ k2 * c1) =
      algebraMap R (Localization.Away g) (g ^ k1 * c2) := congrArg _ hR
  simpa [map_mul, mul_comm] using this

set_option maxHeartbeats 1600000 in
private lemma blowup_app_bijective_affine {X B : Scheme.{0}} (π : B ⟶ X) (IZ : X.IdealSheafData)
    (hπ : IsBlowup π IZ) (U : X.affineOpens)
    [IsDomain Γ(X, U)] [IsNoetherianRing Γ(X, U)] [IsIntegrallyClosed Γ(X, U)]
    (hI_ne : IZ.ideal U ≠ ⊥) :
    Function.Bijective (π.app U.1).hom := by
  obtain ⟨g0, hg0I, hg0_ne⟩ : ∃ g ∈ IZ.ideal U, g ≠ 0 := by
    by_contra hall; push Not at hall
    exact hI_ne (le_antisymm (fun a ha ↦ hall a ha) bot_le)
  have hchart_all : ∀ (g : {g : Γ(X, U) // g ∈ IZ.ideal U ∧ g ≠ 0}),
      ∃ (Vg : B.affineOpens) (hVg : Vg.1 ≤ π ⁻¹ᵁ U.1)
        (eg : blowupRing (IZ.ideal U) g.2.1 ≃+* Γ(B, Vg)),
        eg.toRingHom.comp (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g.2.1)) =
          (π.appLE U.1 Vg.1 hVg).hom ∧
        (IZ.comap π).ideal Vg = Ideal.span {(π.appLE U.1 Vg.1 hVg).hom g.1} ∧
        (∀ (W : B.affineOpens) (hW : W.1 ≤ π ⁻¹ᵁ U.1),
          (π.appLE U.1 W.1 hW).hom g.1 ∈ nonZeroDivisors Γ(B, W) →
          (IZ.comap π).ideal W = Ideal.span {(π.appLE U.1 W.1 hW).hom g.1} →
          W.1 ≤ Vg.1) := fun g ↦ blowup_chart_iso π IZ hπ U g.1 g.2.1 g.2.2
  choose Vg hVg eg heg_comp hIE_Vg hVg_max using hchart_all
  let g0' : {g : Γ(X, U) // g ∈ IZ.ideal U ∧ g ≠ 0} := ⟨g0, hg0I, hg0_ne⟩
  have hVg_cov : ∀ b ∈ π ⁻¹ᵁ U.1, ∃ g : {g : Γ(X, U) // g ∈ IZ.ideal U ∧ g ≠ 0}, b ∈ (Vg g).1 := by
    intro b hb
    obtain ⟨g, hgI, hg0, W, hW, hbW, hgnzd_W, hgen_W⟩ := blowup_chart_cov π IZ hπ U b hb
    exact ⟨⟨g, hgI, hg0⟩, hVg_max ⟨g, hgI, hg0⟩ W hW hgnzd_W hgen_W hbW⟩
  constructor
  · intro r1 r2 hreq
    have hres : (π.appLE U.1 (Vg g0').1 (hVg g0')).hom r1 =
        (π.appLE U.1 (Vg g0').1 (hVg g0')).hom r2 := by
      change (B.presheaf.map (homOfLE (hVg g0')).op).hom ((π.app U.1).hom r1) =
        (B.presheaf.map (homOfLE (hVg g0')).op).hom ((π.app U.1).hom r2)
      rw [hreq]
    rw [← RingHom.congr_fun (heg_comp g0') r1, ← RingHom.congr_fun (heg_comp g0') r2] at hres
    have hbg := (eg g0').injective hres
    have hval := congrArg Subtype.val hbg
    have hle : Submonoid.powers g0 ≤ nonZeroDivisors Γ(X, U) :=
      Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg0_ne)
    exact IsLocalization.injective (Localization.Away g0) hle hval
  · intro s
    let toFrac : ∀ g : {g : Γ(X, U) // g ∈ IZ.ideal U ∧ g ≠ 0},
        blowupRing (IZ.ideal U) g.2.1 →+* FractionRing Γ(X, U) := fun g ↦
      blowupRingToFrac (IZ.ideal U) g.2.1 g.2.2
    let secFrac : ∀ g : {g : Γ(X, U) // g ∈ IZ.ideal U ∧ g ≠ 0}, FractionRing Γ(X, U) :=
      fun g ↦ toFrac g ((eg g).symm ((B.presheaf.map (homOfLE (hVg g)).op).hom s))
    have hsec_eq : ∀ g1 g2 : {g : Γ(X, U) // g ∈ IZ.ideal U ∧ g ≠ 0},
        secFrac g1 = secFrac g2 := by
      intro g1 g2
      let a2 : Γ(B, Vg g1) := (π.appLE U.1 (Vg g1).1 (hVg g1)).hom g2.1
      let W : B.affineOpens := B.affineBasicOpen a2
      have hW_Vg1 : W.1 ≤ (Vg g1).1 := B.basicOpen_le a2
      have hW_U : W.1 ≤ π ⁻¹ᵁ U.1 := le_trans hW_Vg1 (hVg g1)
      have ha2_unit : IsUnit ((π.appLE U.1 W.1 hW_U).hom g2.1) := by
        have hnat : (B.presheaf.map (homOfLE hW_Vg1).op).hom a2 = (π.appLE U.1 W.1 hW_U).hom g2.1 := by
          have h1 := Scheme.Hom.appLE_map π (hVg g1) (homOfLE hW_Vg1).op
          exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) g2.1
        rw [← hnat]
        exact B.toRingedSpace.isUnit_res_basicOpen a2
      have hW_Vg2 : W.1 ≤ (Vg g2).1 := by
        apply hVg_max g2 W hW_U ha2_unit.mem_nonZeroDivisors
        rw [Ideal.span_singleton_eq_top.mpr ha2_unit, eq_top_iff]
        intro y _
        rw [ideal_comap_affine IZ π U W hW_U]
        have hg2_mem : (π.appLE U.1 W.1 hW_U).hom g2.1 ∈ (IZ.ideal U).map (π.appLE U.1 W.1 hW_U).hom :=
          Ideal.mem_map_of_mem _ g2.2.1
        obtain ⟨v, hv⟩ := ha2_unit
        have h1_mem : (1 : Γ(B, W)) ∈ (IZ.ideal U).map (π.appLE U.1 W.1 hW_U).hom := by
          have hmul := Ideal.mul_mem_left ((IZ.ideal U).map (π.appLE U.1 W.1 hW_U).hom)
            (v⁻¹ : (Γ(B, W))ˣ).val hg2_mem
          rwa [← hv, Units.inv_mul] at hmul
        exact (Ideal.eq_top_iff_one _).mpr h1_mem ▸ Submodule.mem_top
      let y1 := (eg g1).symm ((B.presheaf.map (homOfLE (hVg g1)).op).hom s)
      let y2 := (eg g2).symm ((B.presheaf.map (homOfLE (hVg g2)).op).hom s)
      obtain ⟨k1, c1, _, hy1⟩ := y1.2
      obtain ⟨k2, c2, _, hy2⟩ := y2.2
      have hmul1 : (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g1.2.1) g1.1) ^ k1 * y1 =
          algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g1.2.1) c1 := by
        apply Subtype.ext
        change (algebraMap Γ(X, U) (Localization.Away g1.1) g1.1) ^ k1 * y1.1 = _
        rw [hy1, ← map_pow]
        exact IsLocalization.mk'_spec' (Localization.Away g1.1) c1 (powMemPowers g1.1 k1)
      have hmul2 : (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g2.2.1) g2.1) ^ k2 * y2 =
          algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g2.2.1) c2 := by
        apply Subtype.ext
        change (algebraMap Γ(X, U) (Localization.Away g2.1) g2.1) ^ k2 * y2.1 = _
        rw [hy2, ← map_pow]
        exact IsLocalization.mk'_spec' (Localization.Away g2.1) c2 (powMemPowers g2.1 k2)
      have hW_eq : (π.appLE U.1 W.1 hW_U).hom (g1.1 ^ k1 * c2) =
          (π.appLE U.1 W.1 hW_U).hom (g2.1 ^ k2 * c1) := by
        have h1 : (π.appLE U.1 (Vg g1).1 (hVg g1)).hom (g1.1 ^ k1) *
            (B.presheaf.map (homOfLE (hVg g1)).op).hom s =
            (π.appLE U.1 (Vg g1).1 (hVg g1)).hom c1 := by
          have h := congrArg (eg g1) hmul1
          have heg1 : ∀ r, eg g1 (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g1.2.1) r) =
              (π.appLE U.1 (Vg g1).1 (hVg g1)).hom r := RingHom.congr_fun (heg_comp g1)
          rw [map_mul, map_pow, heg1 g1.1, heg1 c1, RingEquiv.apply_symm_apply, ← map_pow] at h
          exact h
        have h2 : (π.appLE U.1 (Vg g2).1 (hVg g2)).hom (g2.1 ^ k2) *
            (B.presheaf.map (homOfLE (hVg g2)).op).hom s =
            (π.appLE U.1 (Vg g2).1 (hVg g2)).hom c2 := by
          have h := congrArg (eg g2) hmul2
          have heg2 : ∀ r, eg g2 (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g2.2.1) r) =
              (π.appLE U.1 (Vg g2).1 (hVg g2)).hom r := RingHom.congr_fun (heg_comp g2)
          rw [map_mul, map_pow, heg2 g2.1, heg2 c2, RingEquiv.apply_symm_apply, ← map_pow] at h
          exact h
        have h1W := congrArg (B.presheaf.map (homOfLE hW_Vg1).op).hom h1
        have h2W := congrArg (B.presheaf.map (homOfLE hW_Vg2).op).hom h2
        rw [map_mul] at h1W h2W
        have hres1 : (B.presheaf.map (homOfLE hW_Vg1).op).hom ((B.presheaf.map (homOfLE (hVg g1)).op).hom s) =
            (B.presheaf.map (homOfLE hW_U).op).hom s := by
          change (B.presheaf.map (homOfLE (hVg g1)).op ≫ B.presheaf.map (homOfLE hW_Vg1).op).hom s = _
          rw [← Functor.map_comp, ← op_comp]; rfl
        have hres2 : (B.presheaf.map (homOfLE hW_Vg2).op).hom ((B.presheaf.map (homOfLE (hVg g2)).op).hom s) =
            (B.presheaf.map (homOfLE hW_U).op).hom s := by
          change (B.presheaf.map (homOfLE (hVg g2)).op ≫ B.presheaf.map (homOfLE hW_Vg2).op).hom s = _
          rw [← Functor.map_comp, ← op_comp]; rfl
        have ha1 : ∀ r, (B.presheaf.map (homOfLE hW_Vg1).op).hom ((π.appLE U.1 (Vg g1).1 (hVg g1)).hom r) =
            (π.appLE U.1 W.1 hW_U).hom r := fun r ↦
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_map π (hVg g1) (homOfLE hW_Vg1).op)) r
        have ha2 : ∀ r, (B.presheaf.map (homOfLE hW_Vg2).op).hom ((π.appLE U.1 (Vg g2).1 (hVg g2)).hom r) =
            (π.appLE U.1 W.1 hW_U).hom r := fun r ↦
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_map π (hVg g2) (homOfLE hW_Vg2).op)) r
        rw [hres1, ha1, ha1] at h1W
        rw [hres2, ha2, ha2] at h2W
        rw [map_mul, map_mul, ← h1W, ← h2W]
        ring
      have ha2_ne : a2 ≠ 0 := by
        intro h0
        have hbg2 : algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g1.2.1) g2.1 = 0 := by
          apply (eg g1).injective
          rw [map_zero]
          exact (RingHom.congr_fun (heg_comp g1) g2.1).trans h0
        have hval := congrArg Subtype.val hbg2
        have hle : Submonoid.powers g1.1 ≤ nonZeroDivisors Γ(X, U) :=
          Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero g1.2.2)
        exact g2.2.2 (IsLocalization.injective (Localization.Away g1.1) hle (by simpa using hval))
      have hW_inj : Function.Injective (π.appLE U.1 W.1 hW_U).hom := by
        have : IsDomain (blowupRing (IZ.ideal U) g1.2.1) := blowupRing_isDomain (IZ.ideal U) g1.2.1 g1.2.2
        have : IsDomain Γ(B, Vg g1) := (eg g1).symm.toMulEquiv.isDomain _
        let := (Vg g1).2.isLocalization_basicOpen a2
        have hloc_inj : Function.Injective (B.presheaf.map (homOfLE hW_Vg1).op).hom := by
          change Function.Injective (algebraMap Γ(B, (Vg g1).1) Γ(B, B.basicOpen a2))
          exact IsLocalization.injective Γ(B, B.basicOpen a2)
            (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha2_ne))
        have hVg1_inj : Function.Injective (π.appLE U.1 (Vg g1).1 (hVg g1)).hom := by
          rw [← heg_comp g1]
          apply (eg g1).injective.comp
          intro r1 r2 h
          have hval := congrArg Subtype.val h
          have hle : Submonoid.powers g1.1 ≤ nonZeroDivisors Γ(X, U) :=
            Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero g1.2.2)
          exact IsLocalization.injective (Localization.Away g1.1) hle hval
        have hcomp : (π.appLE U.1 W.1 hW_U).hom =
            (B.presheaf.map (homOfLE hW_Vg1).op).hom.comp (π.appLE U.1 (Vg g1).1 (hVg g1)).hom := by
          ext r
          exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_map π (hVg g1) (homOfLE hW_Vg1).op)) r).symm
        rw [hcomp]
        exact hloc_inj.comp hVg1_inj
      have hR_eq : g1.1 ^ k1 * c2 = g2.1 ^ k2 * c1 := hW_inj hW_eq
      have hF1 : algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g1.1 ^ k1) * secFrac g1 =
          algebraMap Γ(X, U) (FractionRing Γ(X, U)) c1 := by
        have h1 := congrArg (toFrac g1) hmul1
        have hto : ∀ r, toFrac g1 (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g1.2.1) r) =
            algebraMap Γ(X, U) (FractionRing Γ(X, U)) r := fun r ↦ IsLocalization.lift_eq _ r
        rw [map_mul, map_pow, hto, hto, ← map_pow] at h1
        exact h1
      have hF2 : algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g2.1 ^ k2) * secFrac g2 =
          algebraMap Γ(X, U) (FractionRing Γ(X, U)) c2 := by
        have h2 := congrArg (toFrac g2) hmul2
        have hto : ∀ r, toFrac g2 (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g2.2.1) r) =
            algebraMap Γ(X, U) (FractionRing Γ(X, U)) r := fun r ↦ IsLocalization.lift_eq _ r
        rw [map_mul, map_pow, hto, hto, ← map_pow] at h2
        exact h2
      have hne_prod : algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g1.1 ^ k1 * g2.1 ^ k2) ≠ 0 := by
        intro h0
        exact mul_ne_zero (pow_ne_zero k1 g1.2.2) (pow_ne_zero k2 g2.2.2)
          (IsFractionRing.injective Γ(X, U) (FractionRing Γ(X, U)) (by simpa using h0))
      apply mul_left_cancel₀ hne_prod
      calc algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g1.1 ^ k1 * g2.1 ^ k2) * secFrac g1
          = algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g2.1 ^ k2) *
            (algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g1.1 ^ k1) * secFrac g1) := by rw [map_mul]; ring
        _ = algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g2.1 ^ k2 * c1) := by rw [hF1, map_mul]
        _ = algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g1.1 ^ k1 * c2) := by rw [hR_eq]
        _ = algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g1.1 ^ k1) *
            (algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g2.1 ^ k2) * secFrac g2) := by rw [hF2, map_mul]
        _ = algebraMap Γ(X, U) (FractionRing Γ(X, U)) (g1.1 ^ k1 * g2.1 ^ k2) * secFrac g2 := by
            rw [map_mul]; ring
    obtain ⟨r, hr⟩ := mem_range_of_mem_blowupRing_forall (IZ.ideal U) hI_ne (x := secFrac g0')
      (fun g hgI hg0 ↦ by
        let g' : {g : Γ(X, U) // g ∈ IZ.ideal U ∧ g ≠ 0} := ⟨g, hgI, hg0⟩
        rw [hsec_eq g0' g']
        obtain ⟨k, c, hcI, hy⟩ := ((eg g').symm ((B.presheaf.map (homOfLE (hVg g')).op).hom s)).2
        refine ⟨k, c, hcI, ?_⟩
        have hmul : (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) hgI) g) ^ k *
            (eg g').symm ((B.presheaf.map (homOfLE (hVg g')).op).hom s) =
            algebraMap Γ(X, U) (blowupRing (IZ.ideal U) hgI) c := by
          apply Subtype.ext
          change (algebraMap Γ(X, U) (Localization.Away g) g) ^ k * _ = _
          rw [hy, ← map_pow]
          exact IsLocalization.mk'_spec' (Localization.Away g) c (powMemPowers g k)
        have h1 := congrArg (toFrac g') hmul
        have hto : ∀ a, toFrac g' (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) hgI) a) =
            algebraMap Γ(X, U) (FractionRing Γ(X, U)) a := fun a ↦ IsLocalization.lift_eq _ a
        rw [map_mul, map_pow, hto, hto, ← map_pow] at h1
        exact h1)
    refine ⟨r, ?_⟩
    apply TopCat.Sheaf.eq_of_locally_eq' B.sheaf (fun g ↦ (Vg g).1) (π ⁻¹ᵁ U.1)
      (fun g ↦ homOfLE (hVg g))
      (fun b hb ↦ by
        obtain ⟨g, hbg⟩ := hVg_cov b hb
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨g, hbg⟩)
    intro g
    change (B.presheaf.map (homOfLE (hVg g)).op).hom ((π.app U.1).hom r) =
      (B.presheaf.map (homOfLE (hVg g)).op).hom s
    apply (eg g).symm.injective
    apply blowupRing_toFrac_injective (IZ.ideal U) g.2.1 g.2.2
    have hlhs : (eg g).symm ((B.presheaf.map (homOfLE (hVg g)).op).hom ((π.app U.1).hom r)) =
        algebraMap Γ(X, U) (blowupRing (IZ.ideal U) g.2.1) r :=
      (eg g).injective ((eg g).apply_symm_apply _ |>.trans (RingHom.congr_fun (heg_comp g) r).symm)
    rw [hlhs, blowupRingToFrac_algebraMap (IZ.ideal U) g.2.1 g.2.2 r, hr]
    exact hsec_eq g0' g

set_option maxHeartbeats 400000 in
private lemma blowup_main_parts
    {X Y Z B C : Scheme.{0}} (s : X ⟶ Spec (.of ℂ))
    (hX_int : IsIntegral X) (hs : Smooth s) (_ : IsComplexProjective s)
    (j : Y ⟶ X) (hj : IsClosedImmersion j) (hY_int : IsIntegral Y) (hjs : Smooth (j ≫ s))
    (hj_cart : IsEffectiveCartierIdeal j.ker)
    (k : Z ⟶ Y) (hk : IsClosedImmersion k) (hZ_int : IsIntegral Z)
    (hk_strict : Set.range k ⊂ (Set.univ : Set Y))
    (π : B ⟶ X) (p : C ⟶ Y)
    (hπ : IsBlowup π (k ≫ j).ker) (hp : IsBlowup p k.ker) :
    ∃ i : C ⟶ B,
      IsClosedImmersion i ∧ i ≫ π = p ≫ j ∧
      i.ker = strictTransformIdeal π j.ker (k ≫ j).ker ∧
      IsEffectiveCartierIdeal i.ker ∧
      j.ker.comap π = idealMul ((k ≫ j).ker.comap π) i.ker ∧
      ((k ≫ j).ker.comap π).map π = (k ≫ j).ker ∧
      (∀ U : X.Opens, Function.Bijective (π.app U).hom) ∧
      (∀ U : X.Opens,
        (π.app U).hom '' (idealSections (k ≫ j).ker U : Set Γ(X, U)) =
          (idealSections ((k ≫ j).ker.comap π) (π ⁻¹ᵁ U) : Set Γ(B, π ⁻¹ᵁ U))) := by
  let IY := j.ker
  let IZ := (k ≫ j).ker
  let IE := IZ.comap π
  let I' := strictTransformIdeal π IY IZ
  -- Part (1) - from parent proof!
  obtain ⟨q, hq, hqBl⟩ := strict_transform_blowup j k π hπ
  obtain ⟨a, ha, _⟩ := hqBl.2 C p hp.1
  obtain ⟨b, hb, _⟩ := hp.2 I'.subscheme q hqBl.1
  have hab : a ≫ b = 𝟙 C :=
    (hp.2 C p hp.1).unique (by rw [Category.assoc, hb, ha])
      (Category.id_comp _)
  have hba : b ≫ a = 𝟙 I'.subscheme :=
    (hqBl.2 I'.subscheme q hqBl.1).unique
      (by rw [Category.assoc, ha, hb]) (Category.id_comp _)
  have : IsIso a := ⟨b, hab, hba⟩
  let i : C ⟶ B := a ≫ I'.subschemeι
  have hi_closed : IsClosedImmersion i := inferInstance
  have hi_comm : i ≫ π = p ≫ j := by
    dsimp only [i]
    rw [Category.assoc, ← hq, ← Category.assoc, ha]
  have hi_ker : i.ker = I' := by
    dsimp only [i]
    rw [Scheme.Hom.ker_comp_of_isIso, I'.ker_subschemeι]
  have hIZ_ne_bot : ∀ (U : X.affineOpens), Nonempty U.1 → IZ.ideal U ≠ ⊥ := by
    intro U hUne hbot
    have hnot_univ : Set.range k ≠ Set.univ := hk_strict.ne
    obtain ⟨y, hy⟩ : ∃ y : Y, y ∉ Set.range k := by
      by_contra hall; push Not at hall
      exact hnot_univ (Set.eq_univ_of_forall hall)
    have hjy_not : j y ∉ IZ.support := by
      intro hmem
      have hrange : (IZ.support : Set X) = Set.range (k ≫ j) := by
        have h1 : ((k ≫ j).ker.support : Set X) = closure (Set.range (k ≫ j)) :=
          Scheme.Hom.support_ker (k ≫ j)
        rw [h1, (k ≫ j).isClosedEmbedding.isClosed_range.closure_eq]
      have hmem' : j y ∈ (IZ.support : Set X) := hmem
      rw [hrange] at hmem'
      obtain ⟨z, hz⟩ := hmem'
      exact hy ⟨z, hj.isClosedEmbedding.injective hz⟩
    have hVne : Nonempty (IZ.support.compl : X.Opens) := ⟨⟨j y, hjy_not⟩⟩
    obtain ⟨⟨x, hxU, hxV⟩⟩ := integral_inter_nonempty hUne hVne
    have hx_supp : x ∈ IZ.support := by
      rw [IZ.mem_support_iff_of_mem hxU, hbot]
      simp [Scheme.zeroLocus]
    exact hxV hx_supp
  have hU_alg_props : ∀ (U : X.affineOpens), Nonempty U.1 →
      IsNoetherianRing Γ(X, U) ∧ IsIntegrallyClosed Γ(X, U) := by
    intro U hUne
    have : IsDomain Γ(X, U) := hX_int.component_integral U.1
    let φ : ℂ →+* Γ(X, U) := (s.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
    let : Algebra ℂ Γ(X, U) := φ.toAlgebra
    have : Algebra.Smooth ℂ Γ(X, U) := smooth_complex_algebra s hs U
    have : Algebra.FinitePresentation ℂ Γ(X, U) := Algebra.Smooth.finitePresentation
    have : Algebra.FiniteType ℂ Γ(X, U) := inferInstance
    exact ⟨Algebra.FiniteType.isNoetherianRing ℂ Γ(X, U), smooth_isIntegrallyClosed⟩
  have hIZ_prime : ∀ (U : X.affineOpens), IZ.ideal U ≠ ⊤ → (IZ.ideal U).IsPrime := by
    intro U hne
    have hker : IZ.ideal U = RingHom.ker ((k ≫ j).app U.1).hom := Scheme.Hom.ker_apply (k ≫ j) U
    have hne_pre : Nonempty ((k ≫ j) ⁻¹ᵁ U.1 : Z.Opens) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hbot : (k ≫ j) ⁻¹ᵁ U.1 = ⊥ := by
        ext z; change z ∈ (k ≫ j) ⁻¹ᵁ U.1 ↔ False; simp only [iff_false]; exact fun hz ↦ h.false ⟨z, hz⟩
      have hsub : Subsingleton Γ(Z, (k ≫ j) ⁻¹ᵁ U.1) := by rw [hbot]; exact subsingleton_gamma_bot Z
      have htop : IZ.ideal U = ⊤ := by
        rw [hker, eq_top_iff]; intro x _; exact Subsingleton.elim _ _
      exact hne htop
    have : IsDomain Γ(Z, (k ≫ j) ⁻¹ᵁ U.1) := hZ_int.component_integral ((k ≫ j) ⁻¹ᵁ U.1)
    rw [hker]
    exact RingHom.ker_isPrime ((k ≫ j).app U.1).hom
  have hIY_prime : ∀ (U : X.affineOpens), IY.ideal U ≠ ⊤ → (IY.ideal U).IsPrime := by
    intro U hne
    have hker : IY.ideal U = RingHom.ker (j.app U.1).hom := Scheme.Hom.ker_apply j U
    have hne_pre : Nonempty (j ⁻¹ᵁ U.1 : Y.Opens) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hbot : j ⁻¹ᵁ U.1 = ⊥ := by
        ext y; change y ∈ j ⁻¹ᵁ U.1 ↔ False; simp only [iff_false]; exact fun hy ↦ h.false ⟨y, hy⟩
      have hsub : Subsingleton Γ(Y, j ⁻¹ᵁ U.1) := by rw [hbot]; exact subsingleton_gamma_bot Y
      have htop : IY.ideal U = ⊤ := by
        rw [hker, eq_top_iff]; intro x _; exact Subsingleton.elim _ _
      exact hne htop
    have : IsDomain Γ(Y, j ⁻¹ᵁ U.1) := hY_int.component_integral (j ⁻¹ᵁ U.1)
    rw [hker]
    exact RingHom.ker_isPrime (j.app U.1).hom
  -- Part (2) - Local Cartier + ideal factorization on blowup charts!
  have hPart2_local : ∀ b : B, ∃ V : B.affineOpens, b ∈ V.1 ∧
      (∃ a : Γ(B, V), a ∈ nonZeroDivisors Γ(B, V) ∧ I'.ideal V = Ideal.span {a}) ∧
      (IY.comap π).ideal V = (IE.ideal V) * (I'.ideal V) := by
    intro b
    obtain ⟨U, hπbU, f, hf_nzd, hf_gen⟩ := hj_cart (π b)
    have hUne : Nonempty U.1 := ⟨⟨π b, hπbU⟩⟩
    have : IsDomain Γ(X, U) := hX_int.component_integral U.1
    obtain ⟨g, hgI, hg0, W, hW, hbW, hgnzd_W, hgen_W⟩ := blowup_chart_cov π IZ hπ U b hπbU
    obtain ⟨Vg, hVg_le, eg, heg_comp, hIE_Vg, hVg_max⟩ := blowup_chart_iso π IZ hπ U g hgI hg0
    have hbVg : b ∈ Vg.1 := hVg_max W hW hgnzd_W hgen_W hbW
    have hIY_le_IZ : IY.ideal U ≤ IZ.ideal U := Scheme.Hom.le_ker_comp k j U
    have hfI : f ∈ IZ.ideal U := hIY_le_IZ (hf_gen ▸ Ideal.subset_span rfl)
    have hIY_Vg : (IY.comap π).ideal Vg = Ideal.span {(π.appLE U.1 Vg.1 hVg_le).hom f} := by
      rw [ideal_comap_affine IY π U Vg hVg_le, hf_gen, Ideal.map_span, Set.image_singleton]
    by_cases hIY_top : IY.ideal U = ⊤
    · have hIZ_top : IZ.ideal U = ⊤ := top_unique (hIY_top ▸ hIY_le_IZ)
      have hIE_top : IE.ideal Vg = ⊤ := by
        rw [ideal_comap_affine IZ π U Vg hVg_le, hIZ_top, Ideal.map_top]
      have hIY_Vg_top : (IY.comap π).ideal Vg = ⊤ := by
        rw [ideal_comap_affine IY π U Vg hVg_le, hIY_top, Ideal.map_top]
      have hI'_top : I'.ideal Vg = ⊤ := by
        rw [eq_top_iff]
        intro x _
        change x ∈ (((IY.comap π).comap (Scheme.Opens.ι (X := B) IE.support.compl)).map
          (Scheme.Opens.ι (X := B) IE.support.compl)).ideal Vg
        rw [closure_ideal_eq_saturation (IY.comap π) IE hπ.1 Vg ((π.appLE U.1 Vg.1 hVg_le).hom g) hIE_Vg]
        exact ⟨0, by rw [hIY_Vg_top]; trivial⟩
      refine ⟨Vg, hbVg, ⟨1, one_mem _, by rw [hI'_top, Ideal.span_singleton_one]⟩, ?_⟩
      rw [hIY_Vg_top, hIE_top, hI'_top, Ideal.mul_top]
    · have hfprime : (Ideal.span {f}).IsPrime := hf_gen ▸ hIY_prime U hIY_top
      let φX : ℂ →+* Γ(X, U) := (s.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
      let : Algebra ℂ Γ(X, U) := φX.toAlgebra
      let VY : Y.affineOpens := ⟨j ⁻¹ᵁ U.1, U.2.preimage j⟩
      let φY : ℂ →+* Γ(Y, VY) := ((j ≫ s).appLE ⊤ VY.1 le_top).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
      let : Algebra ℂ Γ(Y, VY) := φY.toAlgebra
      have : Algebra.Smooth ℂ Γ(Y, VY) := smooth_complex_algebra (j ≫ s) hjs VY
      have : Algebra.FormallySmooth ℂ Γ(Y, VY) := Algebra.Smooth.formallySmooth
      have hj_comm : (j.app U.1).hom.comp φX = φY := by
        ext c
        have hcomp : s.appLE ⊤ U.1 (fun _ _ ↦ trivial) ≫ j.appLE U.1 VY.1 le_rfl =
            (j ≫ s).appLE ⊤ VY.1 (fun _ _ ↦ trivial) :=
          Scheme.Hom.appLE_comp_appLE j s ⊤ U.1 VY.1 (fun _ _ ↦ trivial) le_rfl
        rw [Scheme.Hom.appLE_eq_app] at hcomp
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c)
      let jAlg : Γ(X, U) →ₐ[ℂ] Γ(Y, VY) :=
        { (j.app U.1).hom with
          commutes' := fun c ↦ RingHom.congr_fun hj_comm c }
      have hj_surj : Function.Surjective jAlg := j.app_surjective U.1 U.2
      have hj_ker : RingHom.ker jAlg.toRingHom = Ideal.span {f} := by
        rw [← hf_gen]; exact (Scheme.Hom.ker_apply j U).symm
      let eQuot : (Γ(X, U) ⧸ Ideal.span {f}) ≃ₐ[ℂ] Γ(Y, VY) :=
        (Ideal.quotientEquivAlgOfEq ℂ hj_ker.symm).trans
          (Ideal.quotientKerAlgEquivOfSurjective hj_surj)
      have : Algebra.FormallySmooth ℂ (Γ(X, U) ⧸ Ideal.span {f}) :=
        Algebra.FormallySmooth.of_equiv eQuot.symm
      have hdiv : ∀ k : ℕ, 1 ≤ k → ∀ c : Γ(X, U), f * c ∈ (IZ.ideal U) ^ k → c ∈ (IZ.ideal U) ^ (k - 1) :=
        fun k hk c hc ↦ mem_pow_pred_of_mul_mem_pow hf_nzd hfI hk hc
      let Bg := blowupRing (IZ.ideal U) hgI
      let h_bg : Bg := ⟨IsLocalization.mk' (Localization.Away g) f (powMemPowers g 1),
        ⟨1, f, by simpa using hfI, rfl⟩⟩
      have hsat_bg := blowupRing_saturation_eq_span (IZ.ideal U) hgI hg0 hfI hfprime hdiv
      have hI'_Vg : I'.ideal Vg = Ideal.span {eg h_bg} := by
        ext y
        obtain ⟨x, rfl⟩ := eg.surjective y
        change eg x ∈ (((IY.comap π).comap (Scheme.Opens.ι (X := B) IE.support.compl)).map
          (Scheme.Opens.ι (X := B) IE.support.compl)).ideal Vg ↔ _
        rw [closure_ideal_eq_saturation (IY.comap π) IE hπ.1 Vg ((π.appLE U.1 Vg.1 hVg_le).hom g) hIE_Vg]
        rw [hIY_Vg]
        have heg_g : (π.appLE U.1 Vg.1 hVg_le).hom g = eg (algebraMap Γ(X, U) Bg g) :=
          (RingHom.congr_fun heg_comp g).symm
        have heg_f : (π.appLE U.1 Vg.1 hVg_le).hom f = eg (algebraMap Γ(X, U) Bg f) :=
          (RingHom.congr_fun heg_comp f).symm
        rw [heg_g, heg_f]
        have hlhs : (∃ N : ℕ, eg (algebraMap Γ(X, U) Bg g) ^ N * eg x ∈ Ideal.span {eg (algebraMap Γ(X, U) Bg f)}) ↔
            ∃ N : ℕ, (algebraMap Γ(X, U) Bg g) ^ N * x ∈ Ideal.span {algebraMap Γ(X, U) Bg f} := by
          constructor <;> rintro ⟨N, hN⟩
          · rw [← map_pow, ← map_mul, Ideal.mem_span_singleton] at hN
            obtain ⟨z, hz⟩ := hN
            obtain ⟨w, rfl⟩ := eg.surjective z
            rw [← map_mul] at hz
            exact ⟨N, Ideal.mem_span_singleton.mpr ⟨w, eg.injective hz⟩⟩
          · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hN
            refine ⟨N, Ideal.mem_span_singleton.mpr ⟨eg w, ?_⟩⟩
            rw [← map_pow, ← map_mul, hw, map_mul]
        rw [hlhs, hsat_bg x, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨w, rfl⟩; exact ⟨eg w, map_mul eg _ _⟩
        · rintro ⟨z, hz⟩; obtain ⟨w, rfl⟩ := eg.surjective z
          rw [← map_mul] at hz; exact ⟨w, eg.injective hz⟩
      have h_bg_nzd : h_bg ∈ nonZeroDivisors Bg := by
        have : IsDomain Bg := blowupRing_isDomain (IZ.ideal U) hgI hg0
        apply mem_nonZeroDivisors_of_ne_zero
        intro h0
        have hf0_bg : algebraMap Γ(X, U) Bg f = 0 := by
          have hgh : algebraMap Γ(X, U) Bg g * h_bg = algebraMap Γ(X, U) Bg f := by
            apply Subtype.ext
            have hspec := IsLocalization.mk'_spec' (Localization.Away g) f (powMemPowers g 1)
            change algebraMap Γ(X, U) (Localization.Away g) (g ^ 1) * _ = _ at hspec
            rw [pow_one] at hspec; exact hspec
          rw [← hgh, h0, mul_zero]
        have hf0 : f = 0 := by
          have hval := congrArg Subtype.val hf0_bg
          have hle : Submonoid.powers g ≤ nonZeroDivisors Γ(X, U) :=
            Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg0)
          exact IsLocalization.injective (Localization.Away g) hle (by simpa using hval)
        exact nonZeroDivisors.ne_zero hf_nzd hf0
      refine ⟨Vg, hbVg, ⟨eg h_bg, nonZeroDivisors_of_ringEquiv eg h_bg_nzd, hI'_Vg⟩, ?_⟩
      rw [hIY_Vg, hIE_Vg, hI'_Vg, Ideal.span_singleton_mul_span_singleton]
      have hmul_eq : (π.appLE U.1 Vg.1 hVg_le).hom g * eg h_bg = (π.appLE U.1 Vg.1 hVg_le).hom f := by
        have heg_g : (π.appLE U.1 Vg.1 hVg_le).hom g = eg (algebraMap Γ(X, U) Bg g) :=
          (RingHom.congr_fun heg_comp g).symm
        have heg_f : (π.appLE U.1 Vg.1 hVg_le).hom f = eg (algebraMap Γ(X, U) Bg f) :=
          (RingHom.congr_fun heg_comp f).symm
        rw [heg_g, heg_f, ← map_mul]
        congr 1
        apply Subtype.ext
        have hspec := IsLocalization.mk'_spec' (Localization.Away g) f (powMemPowers g 1)
        change algebraMap Γ(X, U) (Localization.Away g) (g ^ 1) * _ = _ at hspec
        rw [pow_one] at hspec; exact hspec
      rw [hmul_eq]
  have hI'_cart : IsEffectiveCartierIdeal I' := fun b ↦ by
    obtain ⟨V, hbV, hcart, _⟩ := hPart2_local b
    exact ⟨V, hbV, hcart⟩
  have hPart2_mul : IY.comap π = idealMul IE I' := by
    choose V hbV _ hmul using hPart2_local
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top V ?_ hmul
    exact top_unique fun b _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨b, hbV b⟩
  -- Part (3a) - IE.map π = IZ!
  have hPart3a : IE.map π = IZ := by
    apply le_antisymm
    · intro U
      by_cases hUne : Nonempty U.1
      · by_cases hIZ_top : IZ.ideal U = ⊤
        · rw [hIZ_top]; exact le_top
        · have : IsDomain Γ(X, U) := hX_int.component_integral U.1
          have : IsNoetherianRing Γ(X, U) := (hU_alg_props U hUne).1
          have hI_prime : (IZ.ideal U).IsPrime := hIZ_prime U hIZ_top
          have hI_ne : IZ.ideal U ≠ ⊥ := hIZ_ne_bot U hUne
          intro r hr
          apply mem_of_mem_blowupRing_principal (IZ.ideal U) hI_prime hI_ne
          intro g hgI hg0
          obtain ⟨Vg, hVg_le, eg, heg_comp, hIE_Vg, _⟩ := blowup_chart_iso π IZ hπ U g hgI hg0
          have hr_ker : ((IE.subschemeι ≫ π).app U.1).hom r = 0 :=
            RingHom.mem_ker.mp ((IE.subschemeι ≫ π).ideal_ker_le U hr)
          have hr_Vg : (π.appLE U.1 Vg.1 hVg_le).hom r ∈ IE.ideal Vg := by
            rw [← IE.ker_subschemeι, Scheme.Hom.ker_apply, RingHom.mem_ker]
            have hnat := IE.subschemeι.naturality (homOfLE hVg_le).op
            have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat) ((π.app U.1).hom r)
            change (IE.subschemeι.app Vg.1).hom ((B.presheaf.map (homOfLE hVg_le).op).hom ((π.app U.1).hom r)) =
              (IE.subscheme.presheaf.map _).hom ((IE.subschemeι.app (π ⁻¹ᵁ U.1)).hom ((π.app U.1).hom r)) at h1
            have h2 : (IE.subschemeι.app (π ⁻¹ᵁ U.1)).hom ((π.app U.1).hom r) = 0 := hr_ker
            rw [h2, map_zero] at h1
            exact h1
          rw [hIE_Vg, Ideal.mem_span_singleton] at hr_Vg
          obtain ⟨y, hy⟩ := hr_Vg
          obtain ⟨w, rfl⟩ := eg.surjective y
          have heg_r : (π.appLE U.1 Vg.1 hVg_le).hom r = eg (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) hgI) r) :=
            (RingHom.congr_fun heg_comp r).symm
          have heg_g : (π.appLE U.1 Vg.1 hVg_le).hom g = eg (algebraMap Γ(X, U) (blowupRing (IZ.ideal U) hgI) g) :=
            (RingHom.congr_fun heg_comp g).symm
          rw [heg_r, heg_g, ← map_mul] at hy
          exact Ideal.mem_span_singleton.mpr ⟨w, eg.injective hy⟩
      · rw [not_nonempty_iff] at hUne
        have hbot : U.1 = ⊥ := by
          ext x; change x ∈ U.1 ↔ False; simp only [iff_false]; exact fun hx ↦ hUne.false ⟨x, hx⟩
        have hsub : Subsingleton Γ(X, U) := by rw [hbot]; exact subsingleton_gamma_bot X
        intro r _; exact Subsingleton.elim r 0 ▸ Ideal.zero_mem _
    · exact IZ.le_map_comap π
  -- Part (3b) - Bijectivity of π.app U on all opens!
  have hPart3b_aff : ∀ U : X.affineOpens, Function.Bijective (π.app U.1).hom := by
    intro U
    by_cases hUne : Nonempty U.1
    · have : IsDomain Γ(X, U) := hX_int.component_integral U.1
      have : IsNoetherianRing Γ(X, U) := (hU_alg_props U hUne).1
      have : IsIntegrallyClosed Γ(X, U) := (hU_alg_props U hUne).2
      exact blowup_app_bijective_affine π IZ hπ U (hIZ_ne_bot U hUne)
    · rw [not_nonempty_iff] at hUne
      have hbot : U.1 = ⊥ := by
        ext x; change x ∈ U.1 ↔ False; simp only [iff_false]; exact fun hx ↦ hUne.false ⟨x, hx⟩
      have hpre_bot : π ⁻¹ᵁ U.1 = ⊥ := by rw [hbot]; rfl
      have : Subsingleton Γ(X, U.1) := by rw [hbot]; exact subsingleton_gamma_bot X
      have : Subsingleton Γ(B, π ⁻¹ᵁ U.1) := by rw [hpre_bot]; exact subsingleton_gamma_bot B
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hPart3b : ∀ U : X.Opens, Function.Bijective (π.app U).hom := by
    intro U
    let AffU := { W : X.affineOpens // W.1 ≤ U }
    have hcovU : U ≤ ⨆ W : AffU, W.1.1 := by
      intro x hx
      obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW_aff⟩, hWU⟩, hxW⟩
    constructor
    · intro r1 r2 hreq
      apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun W : AffU ↦ W.1.1) U
        (fun W ↦ homOfLE W.2) hcovU
      intro W
      apply (hPart3b_aff W.1).1
      have hnat := π.naturality (homOfLE W.2).op
      have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat) r1
      have h2 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat) r2
      change (π.app W.1.1).hom ((X.presheaf.map (homOfLE W.2).op).hom r1) =
        (B.presheaf.map _).hom ((π.app U).hom r1) at h1
      change (π.app W.1.1).hom ((X.presheaf.map (homOfLE W.2).op).hom r2) =
        (B.presheaf.map _).hom ((π.app U).hom r2) at h2
      change (π.app W.1.1).hom ((X.presheaf.map (homOfLE W.2).op).hom r1) =
        (π.app W.1.1).hom ((X.presheaf.map (homOfLE W.2).op).hom r2)
      rw [h1, h2, hreq]
    · intro s
      choose sf hsf using fun W : AffU ↦
        (hPart3b_aff W.1).2 ((B.presheaf.map (homOfLE ((Scheme.Hom.preimage_mono π) W.2)).op).hom s)
      have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.obj (fun W : AffU ↦ W.1.1) sf := by
        intro W1 W2
        change (X.presheaf.map (homOfLE (inf_le_left : W1.1.1 ⊓ W2.1.1 ≤ W1.1.1)).op).hom (sf W1) =
          (X.presheaf.map (homOfLE (inf_le_right : W1.1.1 ⊓ W2.1.1 ≤ W2.1.1)).op).hom (sf W2)
        apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf
          (fun V : {V : X.affineOpens // V.1 ≤ W1.1.1 ⊓ W2.1.1} ↦ V.1.1) (W1.1.1 ⊓ W2.1.1)
          (fun V ↦ homOfLE V.2)
          (fun x hx ↦ by
            obtain ⟨_, ⟨V, hV_aff, rfl⟩, hxV, hV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx (W1.1.1 ⊓ W2.1.1).2
            exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV_aff⟩, hV⟩, hxV⟩)
        intro V
        apply (hPart3b_aff V.1).1
        have hnat1 := π.naturality (homOfLE (le_trans V.2 inf_le_left)).op
        have hnat2 := π.naturality (homOfLE (le_trans V.2 inf_le_right)).op
        have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat1) (sf W1)
        have h2 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat2) (sf W2)
        have hl1 : (X.presheaf.map (homOfLE V.2).op).hom
            ((X.presheaf.map (homOfLE (inf_le_left : W1.1.1 ⊓ W2.1.1 ≤ W1.1.1)).op).hom (sf W1)) =
            (X.presheaf.map (homOfLE (le_trans V.2 inf_le_left)).op).hom (sf W1) := by
          change (X.presheaf.map _ ≫ X.presheaf.map _).hom (sf W1) = _
          rw [← Functor.map_comp, ← op_comp]; rfl
        have hl2 : (X.presheaf.map (homOfLE V.2).op).hom
            ((X.presheaf.map (homOfLE (inf_le_right : W1.1.1 ⊓ W2.1.1 ≤ W2.1.1)).op).hom (sf W2)) =
            (X.presheaf.map (homOfLE (le_trans V.2 inf_le_right)).op).hom (sf W2) := by
          change (X.presheaf.map _ ≫ X.presheaf.map _).hom (sf W2) = _
          rw [← Functor.map_comp, ← op_comp]; rfl
        change (π.app V.1.1).hom ((X.presheaf.map (homOfLE V.2).op).hom
            ((X.presheaf.map (homOfLE (inf_le_left : W1.1.1 ⊓ W2.1.1 ≤ W1.1.1)).op).hom (sf W1))) =
          (π.app V.1.1).hom ((X.presheaf.map (homOfLE V.2).op).hom
            ((X.presheaf.map (homOfLE (inf_le_right : W1.1.1 ⊓ W2.1.1 ≤ W2.1.1)).op).hom (sf W2)))
        rw [hl1, hl2]
        change (π.app V.1.1).hom ((X.presheaf.map (homOfLE _).op).hom (sf W1)) =
          (B.presheaf.map _).hom ((π.app W1.1.1).hom (sf W1)) at h1
        change (π.app V.1.1).hom ((X.presheaf.map (homOfLE _).op).hom (sf W2)) =
          (B.presheaf.map _).hom ((π.app W2.1.1).hom (sf W2)) at h2
        rw [h1, h2, hsf W1, hsf W2]
        change (B.presheaf.map _ ≫ B.presheaf.map _).hom s =
          (B.presheaf.map _ ≫ B.presheaf.map _).hom s
        rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
        rfl
      obtain ⟨r, hr, _⟩ := X.sheaf.existsUnique_gluing' (fun W : AffU ↦ W.1.1) U
        (fun W ↦ homOfLE W.2) hcovU sf hcomp
      refine ⟨r, ?_⟩
      apply TopCat.Sheaf.eq_of_locally_eq' B.sheaf (fun W : AffU ↦ π ⁻¹ᵁ W.1.1) (π ⁻¹ᵁ U)
        (fun W ↦ homOfLE ((Scheme.Hom.preimage_mono π) W.2))
        (fun b hb ↦ by
          have hmem := hcovU hb
          rw [TopologicalSpace.Opens.mem_iSup] at hmem ⊢
          exact hmem)
      intro W
      have hnat := π.naturality (homOfLE W.2).op
      have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat) r
      change (π.app W.1.1).hom ((X.presheaf.map (homOfLE W.2).op).hom r) =
        (B.presheaf.map (homOfLE ((Scheme.Hom.preimage_mono π) W.2)).op).hom ((π.app U).hom r) at h1
      change (B.presheaf.map (homOfLE ((Scheme.Hom.preimage_mono π) W.2)).op).hom ((π.app U).hom r) =
        (B.presheaf.map (homOfLE ((Scheme.Hom.preimage_mono π) W.2)).op).hom s
      have hrW : (X.presheaf.map (homOfLE W.2).op).hom r = sf W := hr W
      rw [← h1, hrW, hsf W]
  -- Part (3c) - Image of idealSections IZ U under π.app U equals idealSections IE (π ⁻¹ᵁ U)!
  have hPart3c : ∀ U : X.Opens,
      (π.app U).hom '' (idealSections IZ U : Set Γ(X, U)) =
        (idealSections IE (π ⁻¹ᵁ U) : Set Γ(B, π ⁻¹ᵁ U)) := by
    intro U
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩ W hW
      have hcovW : ∀ b ∈ W.1, ∃ (Vb : X.affineOpens) (hVb : Vb.1 ≤ U)
          (Wb : B.affineOpens) (hWb_W : Wb.1 ≤ W.1) (hWb_V : Wb.1 ≤ π ⁻¹ᵁ Vb.1), b ∈ Wb.1 := by
        intro b hb
        obtain ⟨_, ⟨Vb, hVb_aff, rfl⟩, hπb, hVb⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (hW hb) U.2
        obtain ⟨_, ⟨Wb, hWb_aff, rfl⟩, hbWb, hWb⟩ := B.isBasis_affineOpens.exists_subset_of_mem_open
          (show b ∈ W.1 ⊓ π ⁻¹ᵁ Vb from ⟨hb, hπb⟩) (W.1 ⊓ π ⁻¹ᵁ Vb).2
        exact ⟨⟨Vb, hVb_aff⟩, hVb, ⟨Wb, hWb_aff⟩, le_trans hWb inf_le_left, le_trans hWb inf_le_right, hbWb⟩
      choose Vb hVb Wb hWb_W hWb_V hbWb using fun b : W.1 ↦ hcovW b.1 b.2
      apply mem_ideal_of_cover IE W _ Wb hWb_W
        (fun b hb ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨b, hb⟩, hbWb ⟨b, hb⟩⟩)
      intro b
      have hnat : (B.presheaf.map (homOfLE (hWb_W b)).op).hom
          ((B.presheaf.map (homOfLE hW).op).hom ((π.app U).hom r)) =
          (π.appLE (Vb b).1 (Wb b).1 (hWb_V b)).hom ((X.presheaf.map (homOfLE (hVb b)).op).hom r) := by
        have hL : (B.presheaf.map (homOfLE (hWb_W b)).op).hom
            ((B.presheaf.map (homOfLE hW).op).hom ((π.app U).hom r)) =
            (B.presheaf.map (homOfLE (le_trans (hWb_W b) hW)).op).hom ((π.app U).hom r) := by
          change (B.presheaf.map _ ≫ B.presheaf.map _).hom _ = _
          rw [← Functor.map_comp, ← op_comp]; rfl
        rw [hL]
        have hnat_π := π.naturality (homOfLE (hVb b)).op
        have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat_π) r
        change (π.app (Vb b).1).hom ((X.presheaf.map (homOfLE (hVb b)).op).hom r) =
          (B.presheaf.map _).hom ((π.app U).hom r) at h1
        have h2 := congrArg (B.presheaf.map (homOfLE (hWb_V b)).op).hom h1
        change (π.appLE (Vb b).1 (Wb b).1 (hWb_V b)).hom ((X.presheaf.map (homOfLE (hVb b)).op).hom r) =
          (B.presheaf.map _ ≫ B.presheaf.map _).hom ((π.app U).hom r) at h2
        rw [← Functor.map_comp, ← op_comp] at h2
        exact h2.symm
      rw [hnat, ideal_comap_affine IZ π (Vb b) (Wb b) (hWb_V b)]
      exact Ideal.mem_map_of_mem _ (hr (Vb b) (hVb b))
    · intro hs_mem
      obtain ⟨r, rfl⟩ := (hPart3b U).2 s
      refine ⟨r, fun W hW ↦ ?_, rfl⟩
      have hW_mem : (π.app W.1).hom ((X.presheaf.map (homOfLE hW).op).hom r) ∈
          idealSections IE (π ⁻¹ᵁ W.1) := by
        intro V hV
        have hnat := π.naturality (homOfLE hW).op
        have h1 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat) r
        change (π.app W.1).hom ((X.presheaf.map (homOfLE hW).op).hom r) =
          (B.presheaf.map (homOfLE ((Scheme.Hom.preimage_mono π) hW)).op).hom ((π.app U).hom r) at h1
        rw [h1]
        have hcomp : (B.presheaf.map (homOfLE hV).op).hom
            ((B.presheaf.map (homOfLE ((Scheme.Hom.preimage_mono π) hW)).op).hom ((π.app U).hom r)) =
            (B.presheaf.map (homOfLE (le_trans hV ((Scheme.Hom.preimage_mono π) hW))).op).hom
              ((π.app U).hom r) := by
          change (B.presheaf.map _ ≫ B.presheaf.map _).hom _ = _
          rw [← Functor.map_comp, ← op_comp]; rfl
        rw [hcomp]
        exact hs_mem V (le_trans hV ((Scheme.Hom.preimage_mono π) hW))
      by_cases hWne : Nonempty W.1
      · by_cases hIZ_top : IZ.ideal W = ⊤
        · rw [hIZ_top]; trivial
        · have : IsDomain Γ(X, W) := hX_int.component_integral W.1
          have : IsNoetherianRing Γ(X, W) := (hU_alg_props W hWne).1
          apply mem_of_mem_blowupRing_principal (IZ.ideal W) (hIZ_prime W hIZ_top) (hIZ_ne_bot W hWne)
          intro g hgI hg0
          obtain ⟨Vg, hVg_le, eg, heg_comp, hIE_Vg, _⟩ := blowup_chart_iso π IZ hπ W g hgI hg0
          have hmem_Vg : (π.appLE W.1 Vg.1 hVg_le).hom ((X.presheaf.map (homOfLE hW).op).hom r) ∈
              IE.ideal Vg := hW_mem Vg hVg_le
          rw [hIE_Vg, Ideal.mem_span_singleton] at hmem_Vg
          obtain ⟨y, hy⟩ := hmem_Vg
          obtain ⟨w, rfl⟩ := eg.surjective y
          have heg_r : (π.appLE W.1 Vg.1 hVg_le).hom ((X.presheaf.map (homOfLE hW).op).hom r) =
              eg (algebraMap Γ(X, W) (blowupRing (IZ.ideal W) hgI) ((X.presheaf.map (homOfLE hW).op).hom r)) :=
            (RingHom.congr_fun heg_comp _).symm
          have heg_g : (π.appLE W.1 Vg.1 hVg_le).hom g =
              eg (algebraMap Γ(X, W) (blowupRing (IZ.ideal W) hgI) g) :=
            (RingHom.congr_fun heg_comp g).symm
          rw [heg_r, heg_g, ← map_mul] at hy
          exact Ideal.mem_span_singleton.mpr ⟨w, eg.injective hy⟩
      · rw [not_nonempty_iff] at hWne
        have hbot : W.1 = ⊥ := by
          ext x; change x ∈ W.1 ↔ False; simp only [iff_false]; exact fun hx ↦ hWne.false ⟨x, hx⟩
        have hsub : Subsingleton Γ(X, W) := by rw [hbot]; exact subsingleton_gamma_bot X
        have hzero : (X.presheaf.map (homOfLE hW).op).hom r = 0 := @Subsingleton.elim _ hsub _ _
        rw [hzero]
        exact Ideal.zero_mem _
  refine ⟨i, hi_closed, hi_comm, hi_ker, ?_, ?_, hPart3a, hPart3b, hPart3c⟩
  · rwa [hi_ker]
  · rwa [hi_ker]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_242009_c2.main := by
  intro X Y Z B C s hX hs hproj j hj hY hjs hj_cart k hk hZ hk_strict π p hπ hp
  exact OMA.blowup_main_parts s hX hs hproj j hj hY hjs hj_cart k hk hZ hk_strict π p hπ hp

