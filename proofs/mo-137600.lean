import OMAStatements.S_mo_137600
import Mathlib

namespace OMA_H_O
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

abbrev R := DualNumber ℚ
abbrev S := MvPolynomial (Fin 2) R
noncomputable abbrev 𝒜 : ℕ → Submodule R S := MvPolynomial.homogeneousSubmodule (Fin 2) R
noncomputable abbrev x0 : S := MvPolynomial.X 0
noncomputable abbrev x1 : S := MvPolynomial.X 1
noncomputable instance gA : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
lemma hx0 : x0 ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X R 0
lemma hx1 : x1 ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X R 1
abbrev A0 := Away 𝒜 x0
abbrev A1 := Away 𝒜 x1
abbrev A' := Away 𝒜 (x0 * x1)
noncomputable abbrev ρ : A0 →+* A' := awayMap 𝒜 hx1 rfl
noncomputable abbrev ρ1 : A1 →+* A' := awayMap 𝒜 hx0 (mul_comm x0 x1)
noncomputable abbrev s : A0 := Away.isLocalizationElem hx0 hx1
noncomputable abbrev v : A1 := Away.isLocalizationElem hx1 hx0
noncomputable def epsS : 𝒜 0 := ⟨MvPolynomial.C DualNumber.eps, MvPolynomial.isHomogeneous_C _ _⟩
noncomputable abbrev eps0 : A0 := fromZeroRingHom 𝒜 _ epsS

noncomputable instance algA : Algebra A0 A' := ρ.toAlgebra

lemma F3 : ρ s * ρ1 v = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [s, v, Away.isLocalizationElem, awayMap_mk, val_mul, Away.val_mk, val_one,
    Localization.mk_mul]
  convert Localization.mk_self _ using 2
  simp only [Submonoid.coe_mul]
  ring

noncomputable def g0 : S →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

lemma g0_x0 : g0 x0 = 1 := by simp [g0]
lemma g0_x1 : g0 x1 = Polynomial.X := by simp [g0]

noncomputable def ψ : A0 →+* Polynomial R :=
  (IsLocalization.Away.lift (S := Localization.Away x0) x0
    (show IsUnit (g0 x0) by rw [g0_x0]; exact isUnit_one)).comp (algebraMap A0 (Localization.Away x0))

lemma ψ_s : ψ s = Polynomial.X := by
  simp only [ψ, s, Away.isLocalizationElem, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_mk'_spec]
  simp [g0_x0, g0_x1]

lemma ψ_eps : ψ eps0 = Polynomial.C DualNumber.eps := by
  have : (eps0).val = algebraMap S (Localization.Away x0) (MvPolynomial.C DualNumber.eps) := by
    simp only [eps0, fromZeroRingHom, epsS]
    rfl
  simp only [ψ, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, this]
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_eq]
  simp [g0]

lemma key_gen {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (s e : A)
    [IsLocalization.Away s B] (ψ : A →+* Polynomial R) (hs : ψ s = Polynomial.X)
    (he : ψ e = Polynomial.C DualNumber.eps) (M : Submodule A B) (hM : M.FG) :
    ∃ n : ℕ, ∀ w : B, algebraMap A B s ^ n * w = 1 → algebraMap A B e * w ∉ M := by
  obtain ⟨T, hT⟩ := hM
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (Submonoid.powers s) T
  obtain ⟨N, hN⟩ := b.2
  have h1 : ∀ m ∈ M, ∃ a : A, algebraMap A B a = algebraMap A B (s ^ N) * m := by
    intro m hm
    rw [← hT] at hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha⟩ := hb x hx
      refine ⟨a, ?_⟩
      rw [ha, Algebra.smul_def]
      have h3 : (s ^ N : A) = (b : A) := hN
      rw [h3]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨c, hc⟩ := hy
      exact ⟨a + c, by rw [map_add, ha, hc, mul_add]⟩
    | smul r x _ hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨r * a, ?_⟩
      rw [map_mul, ha, Algebra.smul_def]; ring
  refine ⟨N + 1, fun w hw hmem => ?_⟩
  obtain ⟨a, ha⟩ := h1 _ hmem
  have h4 : algebraMap A B e = algebraMap A B (s * a) := by
    rw [map_mul, ha, map_pow]
    linear_combination (-(algebraMap A B e)) * hw
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s) B).mp h4
  obtain ⟨m, hm⟩ := c.2
  rw [← hm] at hc
  have h5 := congrArg ψ hc
  simp only [map_mul, map_pow, hs, he] at h5
  have h6 := congrArg (fun p => Polynomial.coeff p m) h5
  beta_reduce at h6
  rw [← mul_assoc, ← pow_succ, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul'] at h6
  simp at h6
  exact absurd (congrArg TrivSqZeroExt.snd h6) (by simp)

lemma key (M : Submodule A0 A') (hM : M.FG) :
    ∃ n : ℕ, ∀ w : A', ρ s ^ n * w = 1 → ρ eps0 * w ∉ M := by
  haveI : IsLocalization.Away s A' := Away.isLocalization_mul hx0 hx1 rfl one_ne_zero
  exact key_gen s eps0 ψ ψ_s ψ_eps M hM

lemma pow_inv_gen {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (r : A →+* B)
    (r1 : C →+* B) (s : A) (v : C) (h : r s * r1 v = 1) (n : ℕ) :
    r s ^ n * r1 (v ^ n) = 1 := by
  rw [map_pow, ← mul_pow, h, one_pow]

noncomputable abbrev Y : Scheme.{0} := Proj 𝒜
noncomputable abbrev V0 : Y.Opens := Proj.basicOpen 𝒜 x0
noncomputable abbrev j0 : Spec (.of A0) ⟶ Y := Proj.awayι 𝒜 x0 hx0 Nat.one_pos
noncomputable abbrev j1 : Spec (.of A1) ⟶ Y := Proj.awayι 𝒜 x1 hx1 Nat.one_pos
noncomputable abbrev X : Scheme.{0} := Spec (.of A0) ⨿ Spec (.of A1)
noncomputable abbrev f : X ⟶ Y := coprod.desc j0 j1
noncomputable abbrev q : Spec (.of A') ⟶ X := Spec.map (CommRingCat.ofHom ρ1) ≫ coprod.inr

noncomputable abbrev j' : Spec (.of A') ⟶ Y :=
  Proj.awayι 𝒜 (x0 * x1) (SetLike.mul_mem_graded hx0 hx1) Nat.two_pos

lemma qf1 : q ≫ f = Spec.map (CommRingCat.ofHom ρ1) ≫ j1 := by
  rw [Category.assoc, coprod.inr_desc]

set_option maxHeartbeats 4000000 in
lemma qf2 : Spec.map (CommRingCat.ofHom ρ1) ≫ j1 = j' :=
  Proj.SpecMap_awayMap_awayι ..

set_option maxHeartbeats 4000000 in
lemma qf3 : Spec.map (CommRingCat.ofHom ρ) ≫ j0 = j' :=
  Proj.SpecMap_awayMap_awayι ..

lemma qf : q ≫ f = Spec.map (CommRingCat.ofHom ρ) ≫ j0 := by
  rw [qf1, qf2, qf3]

lemma h0 : (⊤ : (Spec (.of A0)).Opens) ≤ j0 ⁻¹ᵁ V0 := by
  intro p _
  have : j0 p ∈ j0.opensRange := ⟨p, rfl⟩
  rw [Proj.opensRange_awayι] at this
  exact this

lemma hW : (⊤ : (Spec (.of A')).Opens) ≤ q ⁻¹ᵁ (f ⁻¹ᵁ V0) := by
  intro p _
  show (q ≫ f) p ∈ V0
  rw [qf]
  exact h0 (Set.mem_univ ((Spec.map (CommRingCat.ofHom ρ)) p))

noncomputable abbrev Φ : Γ(X, f ⁻¹ᵁ V0) →+* A' :=
  (q.appLE (f ⁻¹ᵁ V0) ⊤ hW ≫ (Scheme.ΓSpecIso (.of A')).hom).hom
noncomputable abbrev α : Γ(Y, V0) →+* A0 :=
  (j0.appLE V0 ⊤ h0 ≫ (Scheme.ΓSpecIso (.of A0)).hom).hom

lemma appLE_hom_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by subst h; rfl

lemma F1cat : f.app V0 ≫ q.appLE (f ⁻¹ᵁ V0) ⊤ hW ≫ (Scheme.ΓSpecIso (.of A')).hom =
    j0.appLE V0 ⊤ h0 ≫ (Scheme.ΓSpecIso (.of A0)).hom ≫ CommRingCat.ofHom ρ := by
  have e1 : f.app V0 ≫ q.appLE (f ⁻¹ᵁ V0) ⊤ hW = (q ≫ f).appLE V0 ⊤ hW :=
    (Scheme.Hom.comp_appLE q f V0 ⊤ hW).symm
  have e2 : (q ≫ f).appLE V0 ⊤ hW =
      (Spec.map (CommRingCat.ofHom ρ) ≫ j0).appLE V0 ⊤ (qf ▸ hW) := appLE_hom_congr qf _ _ _
  have e3 : (Spec.map (CommRingCat.ofHom ρ) ≫ j0).appLE V0 ⊤ (qf ▸ hW) =
      j0.appLE V0 ⊤ h0 ≫ (Spec.map (CommRingCat.ofHom ρ)).appLE ⊤ ⊤ le_top :=
    (Scheme.Hom.appLE_comp_appLE _ _ V0 ⊤ ⊤ h0 le_top).symm
  have e4 : (Spec.map (CommRingCat.ofHom ρ)).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom ρ)).appTop :=
    Scheme.Hom.appLE_eq_app (f := Spec.map (CommRingCat.ofHom ρ)) (U := ⊤)
  calc _ = (f.app V0 ≫ q.appLE (f ⁻¹ᵁ V0) ⊤ hW) ≫ (Scheme.ΓSpecIso (.of A')).hom :=
        (Category.assoc _ _ _).symm
    _ = _ := by rw [e1, e2, e3, e4, Category.assoc, Scheme.ΓSpecIso_naturality]

lemma F1 (a : Γ(Y, V0)) : Φ ((f.app V0).hom a) = ρ (α a) := by
  have := congrArg (fun φ => φ.hom a) F1cat
  exact this

lemma gsec {T : CommRingCat.{0}} {Z : Scheme.{0}} (q' : Spec (.of A') ⟶ Z) (h : Z ⟶ Spec T)
    (φ : T ⟶ .of A') (hq : q' ≫ h = Spec.map φ) (t : T) :
    (Scheme.ΓSpecIso (.of A')).hom.hom (q'.appTop.hom (h.appTop.hom
      ((Scheme.ΓSpecIso T).inv.hom t))) = φ.hom t := by
  have := Scheme.ΓSpecIso_naturality φ
  rw [← hq, Scheme.Hom.comp_appTop] at this
  have h2 := congrArg (fun ψ => ψ.hom ((Scheme.ΓSpecIso T).inv.hom t)) this
  simpa using h2

noncomputable abbrev eX : Γ(X, ⊤) :=
  (f ≫ Proj.toSpecZero 𝒜).appTop.hom ((Scheme.ΓSpecIso (.of (𝒜 0))).inv.hom epsS)
noncomputable abbrev gX (n : ℕ) : Γ(X, ⊤) :=
  (coprodSpec A0 A1).appTop.hom ((Scheme.ΓSpecIso (.of (A0 × A1))).inv.hom (0, v ^ n))
noncomputable abbrev res : Γ(X, ⊤) →+* Γ(X, f ⁻¹ᵁ V0) :=
  (X.presheaf.map (homOfLE le_top).op).hom
noncomputable abbrev Φ' : Γ(X, ⊤) →+* A' := (q.appTop ≫ (Scheme.ΓSpecIso (.of A')).hom).hom

lemma F2a (z : Γ(X, ⊤)) : Φ (res z) = Φ' z := by
  have : X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ V0 ≤ ⊤)).op ≫ q.appLE (f ⁻¹ᵁ V0) ⊤ hW
      = q.appTop := by
    rw [Scheme.Hom.map_appLE]
    exact Scheme.Hom.appLE_eq_app (f := q) (U := ⊤)
  have h2 := congrArg (fun ψ => (Scheme.ΓSpecIso (.of A')).hom.hom (ψ.hom z)) this
  exact h2

lemma F2b : Φ' eX = ρ eps0 := by
  have := gsec q (f ≫ Proj.toSpecZero 𝒜)
    (CommRingCat.ofHom (ρ.comp (fromZeroRingHom 𝒜 _))) ?_ epsS
  · exact this
  · rw [← Category.assoc, qf, Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl

lemma F2c (n : ℕ) : Φ' (gX n) = ρ1 (v ^ n) := by
  have := gsec q (coprodSpec A0 A1)
    (CommRingCat.ofHom (ρ1.comp (RingHom.snd A0 A1))) ?_ (0, v ^ n)
  · exact this
  · rw [Category.assoc, coprodSpec_inr, ← Spec.map_comp]
    rfl

lemma eX2 : eX ^ 2 = 0 := by
  have : epsS ^ 2 = 0 := by
    apply Subtype.ext
    simp only [epsS, pow_two]
    show MvPolynomial.C DualNumber.eps * MvPolynomial.C DualNumber.eps = 0
    rw [← MvPolynomial.C_mul, DualNumber.eps_mul_eps, map_zero]
  rw [eX, ← map_pow, ← map_pow, this, map_zero, map_zero]

lemma adj : Algebra.adjoin (𝒜 0) (Set.range ![x0, x1]) = ⊤ := by
  rw [eq_top_iff]
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C r =>
    have : (MvPolynomial.C r : S) =
        algebraMap (𝒜 0) S ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩ := rfl
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    refine mul_mem hp (Algebra.subset_adjoin ⟨i, ?_⟩)
    fin_cases i <;> rfl

instance ft : Algebra.FiniteType (𝒜 0) S := by
  classical
  exact ⟨⟨Finset.univ.image ![x0, x1], by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact adj⟩⟩

noncomputable def c1 : @RingHom R (𝒜 0) (CommRing.toCommSemiring.toSemiring.toNonAssocSemiring)
    (CommRing.toCommSemiring.toSemiring.toNonAssocSemiring) where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' _ _ := Subtype.ext MvPolynomial.C_mul
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' _ _ := Subtype.ext MvPolynomial.C_add

lemma c1surj : Function.Surjective c1 := by
  rintro ⟨p, hp⟩
  have hp' : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R 0 := hp
  rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hp'
  obtain ⟨r, rfl⟩ := hp'
  exact ⟨r, Subtype.ext rfl⟩

noncomputable abbrev c0 := c1.comp (algebraMap ℚ R)

noncomputable abbrev y : Y ⟶ Scheme.Spec.obj (Opposite.op (CommRingCat.of ℚ)) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom c0)

lemma c0fin : c0.Finite := by
  refine RingHom.Finite.comp (RingHom.Finite.of_surjective c1 c1surj) ?_
  have : Module.Finite ℚ R := by
    show Module.Finite ℚ (ℚ × ℚ)
    infer_instance
  exact RingHom.finite_algebraMap.mpr this

instance yproper : IsProper y := by
  have : IsFinite (Spec.map (CommRingCat.ofHom c0)) := by
    rw [IsFinite.SpecMap_iff]
    exact c0fin
  infer_instance

lemma hsurj : Function.Surjective f := by
  intro p
  have hcov := Proj.iSup_basicOpen_eq_top' 𝒜 ![x0, x1]
    (fun i => ⟨1, by fin_cases i; exacts [hx0, hx1]⟩) adj
  have hp : p ∈ (⨆ i, Proj.basicOpen 𝒜 (![x0, x1] i) : Y.Opens) := by rw [hcov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  fin_cases i
  · have h2 : p ∈ j0.opensRange := by rw [Proj.opensRange_awayι]; exact hi
    obtain ⟨z, rfl⟩ := h2
    refine ⟨(coprod.inl : Spec (.of A0) ⟶ X) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, coprod.inl_desc]
  · have h2 : p ∈ j1.opensRange := by rw [Proj.opensRange_awayι]; exact hi
    obtain ⟨z, rfl⟩ := h2
    refine ⟨(coprod.inr : Spec (.of A1) ⟶ X) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, coprod.inr_desc]

lemma locP (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P] (h0 : P j0) (h1 : P j1) :
    P f := by
  refine IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{0, 0} _ _) ?_
  rintro (_ | _)
  · show P (coprod.inl ≫ f)
    rw [coprod.inl_desc]; exact h0
  · show P (coprod.inr ≫ f)
    rw [coprod.inr_desc]; exact h1

lemma t3 : HasRingHomProperty @Smooth.{0} RingHom.Smooth := inferInstance
lemma t2 : IsZariskiLocalAtSource @Smooth.{0} :=
  @HasRingHomProperty.instIsZariskiLocalAtSource @Smooth.{0} _ t3
lemma t5 : HasRingHomProperty @LocallyQuasiFinite.{0} RingHom.QuasiFinite := inferInstance
lemma t6 : IsZariskiLocalAtSource @LocallyQuasiFinite.{0} :=
  @HasRingHomProperty.instIsZariskiLocalAtSource @LocallyQuasiFinite.{0} _ t5

theorem fin (H : type_of% @OMA.S_mo_137600.main) : False := by
  classical
  have hLQF : LocallyQuasiFinite f := @locP @LocallyQuasiFinite.{0} t6 inferInstance inferInstance
  have hSm : Smooth f := @locP @Smooth.{0} t2 inferInstance inferInstance
  have hqc : QuasiCompact f := QuasiCompact.of_comp f y
  have hfin := H ℚ X Y (f ≫ y) y f rfl inferInstance inferInstance inferInstance inferInstance
    hqc hLQF hsurj hSm V0 (Proj.isAffineOpen_basicOpen 𝒜 x0 hx0 Nat.one_pos)
  letI : Algebra Γ(Y, V0) Γ(X, f ⁻¹ᵁ V0) := (f.app V0).hom.toAlgebra
  obtain ⟨T, hT⟩ := hfin.fg_top
  let M : Submodule A0 A' := Submodule.span A0
    ((fun c : integralClosure Γ(Y, V0) Γ(X, f ⁻¹ᵁ V0) => Φ c.1) '' (T : Set _))
  have hM : M.FG := ⟨(T.image fun c => Φ c.1), by simp [M]⟩
  have hmem : ∀ c : integralClosure Γ(Y, V0) Γ(X, f ⁻¹ᵁ V0), Φ c.1 ∈ M := by
    intro c
    have hc : c ∈ Submodule.span Γ(Y, V0) (T : Set _) := by rw [hT]; trivial
    induction hc using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using M.add_mem hx hy
    | smul a x _ hx =>
      have : Φ ((a • x : integralClosure Γ(Y, V0) Γ(X, f ⁻¹ᵁ V0)).1) = α a • Φ x.1 := by
        show Φ ((f.app V0).hom a * x.1) = ρ (α a) * Φ x.1
        rw [map_mul, F1]
      rw [this]; exact M.smul_mem _ hx
  obtain ⟨n, hn⟩ := key M hM
  have hnil : res (eX * gX n) ∈ integralClosure Γ(Y, V0) Γ(X, f ⁻¹ᵁ V0) := by
    refine ⟨Polynomial.X ^ 2, Polynomial.monic_X_pow 2, ?_⟩
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, ← map_pow, mul_pow, eX2, zero_mul, map_zero]
  apply hn (ρ1 (v ^ n)) ?_ ?_
  · exact pow_inv_gen ρ ρ1 s v F3 n
  · have h := hmem ⟨_, hnil⟩
    have e : Φ (res (eX * gX n)) = ρ eps0 * ρ1 (v ^ n) := by
      rw [F2a, map_mul, F2b, F2c]
    rw [e] at h
    exact h

end OMA_H_O

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137600.main) := fun H => OMA_H_O.fin H
