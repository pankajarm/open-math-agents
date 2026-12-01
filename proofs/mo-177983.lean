import OMAStatements.S_mo_177983
import Mathlib

namespace OMA.S_mo_177983.Proof

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

private abbrev R : Type := MvPolynomial (Fin 2) ℂ
private abbrev S0 : Scheme.{0} := Spec (CommRingCat.of ℂ)
private abbrev A2 : Scheme.{0} := Spec (CommRingCat.of R)

private def sA2 : A2 ⟶ S0 := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

private def fAlg : R →ₐ[ℂ] R :=
  MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 0 * MvPolynomial.X 1]

private def gAlg : R →ₐ[ℂ] R :=
  MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1, MvPolynomial.X 1]

private def fHom : A2 ⟶ A2 := Spec.map (CommRingCat.ofHom fAlg.toRingHom)
private def gHom : A2 ⟶ A2 := Spec.map (CommRingCat.ofHom gAlg.toRingHom)

private lemma hf_struct : fHom ≫ sA2 = sA2 := by
  dsimp [fHom, sA2]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact fAlg.commutes c

private lemma hg_struct : gHom ≫ sA2 = sA2 := by
  dsimp [gHom, sA2]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact gAlg.commutes c

private lemma smooth_algebraMap_R : (algebraMap ℂ R).Smooth := by
  have : Algebra.Smooth ℂ R := ⟨inferInstance, inferInstance⟩
  exact RingHom.smooth_algebraMap.mpr inferInstance

private lemma smooth_sA2 : Smooth sA2 :=
  HasRingHomProperty.Spec_iff (P := @Smooth).mpr smooth_algebraMap_R

private lemma lft_algebraMap_R : (algebraMap ℂ R).FiniteType :=
  RingHom.finiteType_algebraMap.mpr inferInstance

private lemma lft_sA2 : LocallyOfFiniteType sA2 :=
  HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType).mpr lft_algebraMap_R

private def psiF (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d 0 + d 1) + Finsupp.single 1 (d 1)

private def psiG (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 0 + d 1)

private lemma psiF_injective : Function.Injective psiF := by
  intro d₁ d₂ h
  ext i
  have h0 : d₁ 0 + d₁ 1 = d₂ 0 + d₂ 1 := by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
    simpa [psiF] using this
  have h1 : d₁ 1 = d₂ 1 := by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
    simpa [psiF] using this
  fin_cases i
  · change d₁ 0 = d₂ 0; omega
  · exact h1

private lemma psiG_injective : Function.Injective psiG := by
  intro d₁ d₂ h
  ext i
  have h0 : d₁ 0 = d₂ 0 := by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
    simpa [psiG] using this
  have h1 : d₁ 0 + d₁ 1 = d₂ 0 + d₂ 1 := by
    have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
    simpa [psiG] using this
  fin_cases i
  · exact h0
  · change d₁ 1 = d₂ 1; omega

private lemma fin2_finsupp_eq (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i
  fin_cases i <;> simp

private lemma monomial_eq_C_mul_X_pow (d : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial d c =
      MvPolynomial.C c * (MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 1) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_apply, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
  simp only [mul_one, zero_add, ← fin2_finsupp_eq d]

private lemma fAlg_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    fAlg (MvPolynomial.monomial d c) = MvPolynomial.monomial (psiF d) c := by
  rw [monomial_eq_C_mul_X_pow d c, monomial_eq_C_mul_X_pow (psiF d) c]
  simp only [map_mul, map_pow, fAlg, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, psiF,
    Finsupp.add_apply, Finsupp.single_apply]
  change MvPolynomial.C c * (MvPolynomial.X 0) ^ (d 0) *
      ((MvPolynomial.X 0) ^ (d 1) * (MvPolynomial.X 1) ^ (d 1)) =
      MvPolynomial.C c * (MvPolynomial.X 0) ^ (d 0 + d 1 + 0) * (MvPolynomial.X 1) ^ (0 + d 1)
  simp only [add_zero, zero_add, pow_add]
  ring

private lemma gAlg_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    gAlg (MvPolynomial.monomial d c) = MvPolynomial.monomial (psiG d) c := by
  rw [monomial_eq_C_mul_X_pow d c, monomial_eq_C_mul_X_pow (psiG d) c]
  simp only [map_mul, map_pow, gAlg, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, psiG,
    Finsupp.add_apply, Finsupp.single_apply]
  change MvPolynomial.C c * ((MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 0)) *
      (MvPolynomial.X 1) ^ (d 1) =
      MvPolynomial.C c * (MvPolynomial.X 0) ^ (d 0 + 0) * (MvPolynomial.X 1) ^ (0 + (d 0 + d 1))
  simp only [add_zero, zero_add, pow_add]
  ring

private lemma fAlg_coeff_psiF (P : R) (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff (psiF d) (fAlg P) = MvPolynomial.coeff d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [fAlg_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h; simp
    · have h' : psiF e ≠ psiF d := fun heq => h (psiF_injective heq)
      simp [h, h']
  | add p q hp hq =>
    simp [map_add, hp, hq]

private lemma gAlg_coeff_psiG (P : R) (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff (psiG d) (gAlg P) = MvPolynomial.coeff d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [gAlg_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h; simp
    · have h' : psiG e ≠ psiG d := fun heq => h (psiG_injective heq)
      simp [h, h']
  | add p q hp hq =>
    simp [map_add, hp, hq]

private lemma denseRange_fHom : DenseRange fHom.base := by
  change DenseRange (PrimeSpectrum.comap fAlg.toRingHom)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  have hinj : Function.Injective fAlg.toRingHom := by
    intro p q h
    ext d
    rw [← fAlg_coeff_psiF p d, ← fAlg_coeff_psiF q d]
    exact congrArg (MvPolynomial.coeff (psiF d)) h
  rw [(RingHom.injective_iff_ker_eq_bot fAlg.toRingHom).mp hinj]
  exact bot_le

private lemma denseRange_gHom : DenseRange gHom.base := by
  change DenseRange (PrimeSpectrum.comap gAlg.toRingHom)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  have hinj : Function.Injective gAlg.toRingHom := by
    intro p q h
    ext d
    rw [← gAlg_coeff_psiG p d, ← gAlg_coeff_psiG q d]
    exact congrArg (MvPolynomial.coeff (psiG d)) h
  rw [(RingHom.injective_iff_ker_eq_bot gAlg.toRingHom).mp hinj]
  exact bot_le

private def ev0 : R →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (0 : Fin 2 → ℂ)

private def oPt : S0 ⟶ A2 := Spec.map (CommRingCat.ofHom ev0.toRingHom)

private lemma ev0_comp_fAlg (P : R) : ev0 (fAlg P) = ev0 P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [ev0, fAlg]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i _ =>
    fin_cases i <;> simp [ev0, fAlg]

private lemma ev0_comp_gAlg (P : R) : ev0 (gAlg P) = ev0 P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [ev0, gAlg]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i _ =>
    fin_cases i <;> simp [ev0, gAlg]

private lemma ho_f : oPt ≫ fHom = oPt := by
  dsimp [oPt, fHom]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro P
  exact ev0_comp_fAlg P

private lemma ho_g : oPt ≫ gHom = oPt := by
  dsimp [oPt, gHom]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro P
  exact ev0_comp_gAlg P

private lemma ho_s : oPt ≫ sA2 = 𝟙 S0 := by
  dsimp [oPt, sA2]
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact ev0.commutes c

private def pPt : S0 ⟶ pullback fHom gHom :=
  pullback.lift oPt oPt (ho_f.trans ho_g.symm)

private lemma hp_fst : pPt ≫ pullback.fst fHom gHom = oPt := pullback.lift_fst _ _ _
private lemma hp_snd : pPt ≫ pullback.snd fHom gHom = oPt := pullback.lift_snd _ _ _

private lemma hp_struct : pPt ≫ pullback.fst fHom gHom ≫ sA2 = 𝟙 S0 := by
  rw [← Category.assoc, hp_fst, ho_s]

private lemma bot_primeCompl_le_units : (⊥ : Ideal ℂ).primeCompl ≤ IsUnit.submonoid ℂ :=
  fun _ hx => isUnit_iff_ne_zero.mpr hx

private def stalkCEquiv : S0.presheaf.stalk (pt0 ℂ) ≃+* ℂ :=
  (Spec.stalkIso (CommRingCat.of ℂ) (pt0 ℂ)).commRingCatIsoToRingEquiv.trans
    (IsLocalization.atUnits (R := ℂ) (S := Localization.AtPrime (⊥ : Ideal ℂ))
      (⊥ : Ideal ℂ).primeCompl bot_primeCompl_le_units).toRingEquiv.symm

private abbrev oSpec : PrimeSpectrum R := oPt (pt0 ℂ)
private abbrev m0 : Ideal R := oSpec.asIdeal
private instance : m0.IsPrime := oSpec.isPrime

private lemma ev0_ne_zero_of_primeCompl (s : m0.primeCompl) : ev0 s.1 ≠ 0 := by
  intro h
  exact s.2 (show ev0 s.1 ∈ (⊥ : Ideal ℂ) by simp [h])

private lemma ev0_stalkMap_loc (a : R) (s : m0.primeCompl) :
    stalkCEquiv ((oPt.stalkMap (pt0 ℂ)).hom
      ((Spec.stalkIso (CommRingCat.of R) oSpec).inv (Localization.mk a s))) =
    ev0 a / ev0 s.1 := by
  have hs0 : ev0 s.1 ≠ 0 := ev0_ne_zero_of_primeCompl s
  have hloc : (Spec.stalkIso (CommRingCat.of ℂ) (pt0 ℂ)).hom
      ((oPt.stalkMap (pt0 ℂ)).hom
        ((Spec.stalkIso (CommRingCat.of R) oSpec).inv (Localization.mk a s))) =
      Localization.localRingHom m0 (⊥ : Ideal ℂ) ev0.toRingHom rfl
        (Localization.mk a s) := by
    let p0 : PrimeSpectrum ℂ := ⟨⊥, Ideal.isPrime_bot⟩
    have hcomp : (Spec.stalkIso (CommRingCat.of R) (p0.comap ev0.toRingHom)).inv ≫
        (Spec.map (CommRingCat.ofHom ev0.toRingHom)).stalkMap p0 ≫
        (Spec.stalkIso (CommRingCat.of ℂ) p0).hom =
        CommRingCat.ofHom (Localization.localRingHom
          (p0.comap ev0.toRingHom).asIdeal p0.asIdeal ev0.toRingHom rfl) := by
      rw [← Scheme.localRingHom_comp_stalkIso (CommRingCat.ofHom ev0.toRingHom) p0]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      dsimp only [CommRingCat.hom_ofHom]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact congrArg (fun m => m (Localization.mk a s)) hcomp
  change (IsLocalization.atUnits (R := ℂ) (S := Localization.AtPrime (⊥ : Ideal ℂ))
    (⊥ : Ideal ℂ).primeCompl bot_primeCompl_le_units).symm
    ((Spec.stalkIso (CommRingCat.of ℂ) (pt0 ℂ)).hom
      ((oPt.stalkMap (pt0 ℂ)).hom
        ((Spec.stalkIso (CommRingCat.of R) oSpec).inv (Localization.mk a s)))) = ev0 a / ev0 s.1
  have hmk : Localization.localRingHom m0 (⊥ : Ideal ℂ) ev0.toRingHom rfl (Localization.mk a s) =
      IsLocalization.mk' (Localization.AtPrime (⊥ : Ideal ℂ)) (ev0.toRingHom a)
        (⟨ev0.toRingHom s.1, s.2⟩ : (⊥ : Ideal ℂ).primeCompl) := by
    have h1 : (Localization.mk a s : Localization.AtPrime m0) =
        IsLocalization.mk' (Localization.AtPrime m0) a s :=
      congrFun (congrFun Localization.mk_eq_mk' a) s
    rw [h1]
    exact Localization.localRingHom_mk' m0 (⊥ : Ideal ℂ) ev0.toRingHom rfl a s
  rw [hloc, hmk]
  apply (IsLocalization.atUnits (R := ℂ) (S := Localization.AtPrime (⊥ : Ideal ℂ))
    (⊥ : Ideal ℂ).primeCompl bot_primeCompl_le_units).injective
  rw [AlgEquiv.apply_symm_apply]
  change IsLocalization.mk' (Localization.AtPrime (⊥ : Ideal ℂ)) (ev0 a) ⟨ev0 s.1, _⟩ =
    algebraMap ℂ (Localization.AtPrime (⊥ : Ideal ℂ)) (ev0 a / ev0 s.1)
  rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, div_mul_cancel₀ _ hs0]

private lemma loc_pderiv_wd (i : Fin 2) (lam : ℂ)
    (a₁ a₂ : R) (s₁ s₂ : m0.primeCompl)
    (h : Localization.r m0.primeCompl (a₁, s₁) (a₂, s₂)) :
    lam * (ev0 s₁.1 * ev0 (MvPolynomial.pderiv i a₁) - ev0 a₁ * ev0 (MvPolynomial.pderiv i s₁.1)) /
      (ev0 s₁.1) ^ 2 =
    lam * (ev0 s₂.1 * ev0 (MvPolynomial.pderiv i a₂) - ev0 a₂ * ev0 (MvPolynomial.pderiv i s₂.1)) /
      (ev0 s₂.1) ^ 2 := by
  rw [Localization.r_iff_exists] at h
  rcases h with ⟨t, ht⟩
  have ht0 : t.1 ≠ 0 := fun h0 => t.2 (by rw [h0]; exact Ideal.zero_mem _)
  have heq : s₂.1 * a₁ = s₁.1 * a₂ := mul_left_cancel₀ ht0 (by simpa [mul_assoc, mul_left_comm] using ht)
  have hs1 : ev0 s₁.1 ≠ 0 := ev0_ne_zero_of_primeCompl s₁
  have hs2 : ev0 s₂.1 ≠ 0 := ev0_ne_zero_of_primeCompl s₂
  have hev : ev0 s₂.1 * ev0 a₁ = ev0 s₁.1 * ev0 a₂ := by
    simpa [map_mul] using congrArg ev0 heq
  have hd : ev0 s₂.1 * ev0 (MvPolynomial.pderiv i a₁) + ev0 a₁ * ev0 (MvPolynomial.pderiv i s₂.1) =
      ev0 s₁.1 * ev0 (MvPolynomial.pderiv i a₂) + ev0 a₂ * ev0 (MvPolynomial.pderiv i s₁.1) := by
    have := congrArg (fun p => ev0 (MvPolynomial.pderiv i p)) heq
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at this
    linear_combination this
  field_simp [hs1, hs2]
  linear_combination lam * (ev0 s₁.1 * ev0 s₂.1 * hd -
    (ev0 (MvPolynomial.pderiv i s₁.1) * ev0 s₂.1 + ev0 s₁.1 * ev0 (MvPolynomial.pderiv i s₂.1)) * hev)

private def locDer (i : Fin 2) (lam : ℂ) (x : Localization.AtPrime m0) : ℂ :=
  Localization.liftOn x
    (fun a s => lam * (ev0 s.1 * ev0 (MvPolynomial.pderiv i a) -
      ev0 a * ev0 (MvPolynomial.pderiv i s.1)) / (ev0 s.1) ^ 2)
    (fun {_ _ _ _} h => loc_pderiv_wd i lam _ _ _ _ h)

private lemma locDer_add (i : Fin 2) (lam : ℂ) (x y : Localization.AtPrime m0) :
    locDer i lam (x + y) = locDer i lam x + locDer i lam y := by
  induction x using Localization.induction_on with
  | H p =>
    induction y using Localization.induction_on with
    | H q =>
      rcases p with ⟨a, s⟩
      rcases q with ⟨b, t⟩
      have hs : ev0 s.1 ≠ 0 := ev0_ne_zero_of_primeCompl s
      have ht : ev0 t.1 ≠ 0 := ev0_ne_zero_of_primeCompl t
      rw [Localization.add_mk]
      dsimp [locDer]
      simp only [Localization.liftOn_mk, Submonoid.coe_mul, map_add, map_mul,
        Derivation.leibniz, smul_eq_mul]
      field_simp [hs, ht]
      ring

private lemma locDer_mul (i : Fin 2) (lam : ℂ) (x y : Localization.AtPrime m0) :
    locDer i lam (x * y) =
      stalkCEquiv ((oPt.stalkMap (pt0 ℂ)).hom ((Spec.stalkIso (CommRingCat.of R) oSpec).inv x)) *
        locDer i lam y +
      stalkCEquiv ((oPt.stalkMap (pt0 ℂ)).hom ((Spec.stalkIso (CommRingCat.of R) oSpec).inv y)) *
        locDer i lam x := by
  induction x using Localization.induction_on with
  | H p =>
    induction y using Localization.induction_on with
    | H q =>
      rcases p with ⟨a, s⟩
      rcases q with ⟨b, t⟩
      have hs : ev0 s.1 ≠ 0 := ev0_ne_zero_of_primeCompl s
      have ht : ev0 t.1 ≠ 0 := ev0_ne_zero_of_primeCompl t
      rw [Localization.mk_mul, ev0_stalkMap_loc, ev0_stalkMap_loc]
      dsimp [locDer]
      simp only [Localization.liftOn_mk, Submonoid.coe_mul, map_add, map_mul,
        Derivation.leibniz, smul_eq_mul]
      field_simp [hs, ht]
      ring

private lemma stalkIso_hom_germ (P : R) :
    (Spec.stalkIso (CommRingCat.of R) oSpec).hom
      (A2.presheaf.germ ⊤ oSpec trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv P)) =
    Localization.mk P 1 := by
  have hg := congrArg (fun m => m ((Scheme.ΓSpecIso (CommRingCat.of R)).inv P))
    (Spec.germ_stalkMapIso_hom (R := CommRingCat.of R) oSpec)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hg
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv P) = P := by
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom) P = P
    simp
  rw [h1] at hg
  exact hg.trans (Localization.mk_one_eq_algebraMap P).symm

private def mkTangent (i : Fin 2) (lam : ℂ) : TangentVec sA2 oPt where
  toFun u := stalkCEquiv.symm (locDer i lam ((Spec.stalkIso (CommRingCat.of R) oSpec).hom u))
  map_add a b := by
    rw [map_add, locDer_add, map_add]
  map_mul a b := by
    rw [map_mul, locDer_mul, map_add, map_mul, map_mul]
    have hinv : ∀ u, (Spec.stalkIso (CommRingCat.of R) oSpec).inv
        ((Spec.stalkIso (CommRingCat.of R) oSpec).hom u) = u := fun u => by
      change ((Spec.stalkIso (CommRingCat.of R) oSpec).hom ≫
        (Spec.stalkIso (CommRingCat.of R) oSpec).inv) u = u
      simp
    simp only [RingEquiv.symm_apply_apply, hinv]
  map_const c := by
    have hnat : sA2.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv (MvPolynomial.C c) := by
      have := congrArg (fun m => m c)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ R)))
      exact this.symm
    rw [hnat, stalkIso_hom_germ]
    simp [locDer, Localization.liftOn_mk]

private lemma mkTangent_on_germ (i : Fin 2) (lam : ℂ) (P : R) :
    (mkTangent i lam).toFun
      (A2.presheaf.germ ⊤ oSpec trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv P)) =
    stalkCEquiv.symm (lam * ev0 (MvPolynomial.pderiv i P)) := by
  dsimp [mkTangent]
  rw [stalkIso_hom_germ]
  simp [locDer, Localization.liftOn_mk]

private lemma tangentVec_eq_of_X (v₁ v₂ : TangentVec sA2 oPt)
    (h0 : v₁.toFun (A2.presheaf.germ ⊤ oSpec trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (MvPolynomial.X 0))) =
      v₂.toFun (A2.presheaf.germ ⊤ oSpec trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (MvPolynomial.X 0))))
    (h1 : v₁.toFun (A2.presheaf.germ ⊤ oSpec trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (MvPolynomial.X 1))) =
      v₂.toFun (A2.presheaf.germ ⊤ oSpec trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (MvPolynomial.X 1)))) :
    ∀ a, v₁.toFun a = v₂.toFun a := by
  let gmap : R →+* A2.presheaf.stalk oSpec :=
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ A2.presheaf.germ ⊤ oSpec trivial).hom
  have hpoly : ∀ P : R, v₁.toFun (gmap P) = v₂.toFun (gmap P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      have hc : gmap (MvPolynomial.C c) =
          A2.presheaf.germ ⊤ oSpec trivial
            (sA2.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := by
        dsimp [gmap, sA2]
        congr 1
        exact congrArg (fun m => m c)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ R)))
      rw [hc, v₁.map_const, v₂.map_const]
    | add p q hp hq =>
      rw [map_add, v₁.map_add, v₂.map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, v₁.map_mul, v₂.map_mul, hp]
      fin_cases i
      · have hx0 : v₁.toFun (gmap (MvPolynomial.X 0)) = v₂.toFun (gmap (MvPolynomial.X 0)) := h0
        change (oPt.stalkMap (pt0 ℂ)).hom (gmap p) * v₁.toFun (gmap (MvPolynomial.X 0)) + _ =
          (oPt.stalkMap (pt0 ℂ)).hom (gmap p) * v₂.toFun (gmap (MvPolynomial.X 0)) + _
        rw [hx0]
      · have hx1 : v₁.toFun (gmap (MvPolynomial.X 1)) = v₂.toFun (gmap (MvPolynomial.X 1)) := h1
        change (oPt.stalkMap (pt0 ℂ)).hom (gmap p) * v₁.toFun (gmap (MvPolynomial.X 1)) + _ =
          (oPt.stalkMap (pt0 ℂ)).hom (gmap p) * v₂.toFun (gmap (MvPolynomial.X 1)) + _
        rw [hx1]
  intro a
  set x := (Spec.stalkIso (CommRingCat.of R) oSpec).hom a
  have ha : a = (Spec.stalkIso (CommRingCat.of R) oSpec).inv x := by
    change a = ((Spec.stalkIso (CommRingCat.of R) oSpec).hom ≫
      (Spec.stalkIso (CommRingCat.of R) oSpec).inv) a
    simp
  rw [ha]
  induction x using Localization.induction_on with
  | H pair =>
    rcases pair with ⟨num, den⟩
    have hmul_loc : algebraMap R (Localization.AtPrime m0) den.1 *
        Localization.mk num den =
        algebraMap R (Localization.AtPrime m0) num := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    have hinv_alg : ∀ P : R,
        (Spec.stalkIso (CommRingCat.of R) oSpec).inv
          (algebraMap R (Localization.AtPrime m0) P) = gmap P := by
      intro P
      exact congrArg (fun m => m P) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of R) oSpec)
    have hmul_stalk : gmap den.1 * (Spec.stalkIso (CommRingCat.of R) oSpec).inv
        (Localization.mk num den) = gmap num := by
      rw [← hinv_alg den.1, ← hinv_alg num, ← map_mul, hmul_loc]
    have h1' := congrArg v₁.toFun hmul_stalk
    have h2' := congrArg v₂.toFun hmul_stalk
    rw [v₁.map_mul] at h1'
    rw [v₂.map_mul] at h2'
    rw [hpoly num, hpoly den.1] at h1'
    have heq : (oPt.stalkMap (pt0 ℂ)).hom (gmap den.1) *
        v₁.toFun ((Spec.stalkIso (CommRingCat.of R) oSpec).inv (Localization.mk num den)) =
      (oPt.stalkMap (pt0 ℂ)).hom (gmap den.1) *
        v₂.toFun ((Spec.stalkIso (CommRingCat.of R) oSpec).inv (Localization.mk num den)) :=
      add_right_cancel (h1'.trans h2'.symm)
    apply stalkCEquiv.injective
    have heq' := congrArg stalkCEquiv heq
    rw [map_mul, map_mul] at heq'
    have hden_ev : stalkCEquiv ((oPt.stalkMap (pt0 ℂ)).hom (gmap den.1)) = ev0 den.1 := by
      rw [← hinv_alg den.1, ← Localization.mk_one_eq_algebraMap, ev0_stalkMap_loc]
      simp
    rw [hden_ev] at heq'
    exact mul_left_cancel₀ (ev0_ne_zero_of_primeCompl den) heq'

private lemma stalkCongr_germ_eq {q₁ q₂ : S0 ⟶ A2} (hq : q₁ = q₂)
    (s : A2.presheaf.obj (op ⊤)) :
    (A2.presheaf.stalkCongr (.of_eq (congrArg (fun m => m (pt0 ℂ)) hq.symm))).hom
      (A2.presheaf.germ ⊤ (q₂ (pt0 ℂ)) trivial s) =
    A2.presheaf.germ ⊤ (q₁ (pt0 ℂ)) trivial s := by
  subst hq
  simp

private lemma castTangentVec_eq_iff {q₁ q₂ : S0 ⟶ A2} (hq : q₁ = q₂)
    (v₁ v₂ : TangentVec sA2 q₁)
    (h : ∀ a, (castTangentVec hq v₁).toFun a = (castTangentVec hq v₂).toFun a) :
    ∀ a, v₁.toFun a = v₂.toFun a := by
  subst hq
  intro a
  simpa [castTangentVec] using h a

private lemma castTangentVec_castTangentVec {q₁ q₂ q₃ : S0 ⟶ A2}
    (h₁ : q₁ = q₂) (h₂ : q₂ = q₃) (v : TangentVec sA2 q₁) (a : A2.presheaf.stalk (q₃ (pt0 ℂ))) :
    (castTangentVec h₂ (castTangentVec h₁ v)).toFun a =
      (castTangentVec (h₁.trans h₂) v).toFun a := by
  subst h₁; subst h₂
  simp [castTangentVec]

private lemma cast_diff_germ {q : S0 ⟶ A2} (hq : q = oPt)
    (φ : A2 ⟶ A2) (hφ : φ ≫ sA2 = sA2) (hqφ : q ≫ φ = oPt)
    (u0 : TangentVec sA2 oPt) (s : A2.presheaf.obj (op ⊤)) :
    (castTangentVec hqφ (differential φ hφ q (castTangentVec hq.symm u0))).toFun
      (A2.presheaf.germ ⊤ (oPt (pt0 ℂ)) trivial s) =
    u0.toFun (A2.presheaf.germ ⊤ (oPt (pt0 ℂ)) trivial (φ.appTop s)) := by
  subst hq
  dsimp [castTangentVec, differential]
  have hinner : (A2.presheaf.stalkCongr (.of_eq (congrArg (fun m => m (pt0 ℂ)) hqφ.symm))).hom
      (A2.presheaf.germ ⊤ (oPt (pt0 ℂ)) trivial s) =
      A2.presheaf.germ ⊤ ((oPt ≫ φ) (pt0 ℂ)) trivial s :=
    stalkCongr_germ_eq hqφ s
  have h1 : (φ.stalkMap (oPt (pt0 ℂ))).hom
      ((A2.presheaf.stalkCongr (.of_eq (congrArg (fun m => m (pt0 ℂ)) hqφ.symm))).hom
        (A2.presheaf.germ ⊤ (oPt (pt0 ℂ)) trivial s)) =
      A2.presheaf.germ ⊤ (oPt (pt0 ℂ)) trivial (φ.appTop s) := by
    rw [hinner]
    have hg := Scheme.Hom.germ_stalkMap_apply φ ⊤ (oPt (pt0 ℂ)) trivial s
    change (φ.stalkMap (oPt (pt0 ℂ))) (A2.presheaf.germ ⊤ (φ (oPt (pt0 ℂ))) trivial s) = _
    rw [hg]
    rfl
  have houter : ∀ t : A2.presheaf.stalk (oPt (pt0 ℂ)),
      (A2.presheaf.stalkCongr (.of_eq (congrArg (fun m => m (pt0 ℂ)) (rfl : oPt = oPt)))).hom t = t := by
    intro t; simp
  rw [houter]
  exact congrArg u0.toFun h1

private lemma differential_surj :
    ∀ (v : TangentVec sA2 ((pPt ≫ pullback.fst fHom gHom) ≫ fHom)),
      ∃ (u : TangentVec sA2 (pPt ≫ pullback.fst fHom gHom))
        (w : TangentVec sA2 (pPt ≫ pullback.snd fHom gHom)),
        ∀ (a : A2.presheaf.stalk (((pPt ≫ pullback.fst fHom gHom) ≫ fHom) (pt0 ℂ))),
          (differential fHom hf_struct (pPt ≫ pullback.fst fHom gHom) u).toFun a +
          (castTangentVec (by rw [Category.assoc, Category.assoc, pullback.condition])
            (differential gHom hg_struct (pPt ≫ pullback.snd fHom gHom) w)).toFun a = v.toFun a := by
  intro v
  have hzf : (pPt ≫ pullback.fst fHom gHom) ≫ fHom = oPt := by rw [hp_fst, ho_f]
  have hzg : (pPt ≫ pullback.snd fHom gHom) ≫ gHom = oPt := by rw [hp_snd, ho_g]
  let vZ : TangentVec sA2 oPt := castTangentVec hzf v
  let lam0 : ℂ := stalkCEquiv (vZ.toFun (A2.presheaf.germ ⊤ oSpec trivial
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (MvPolynomial.X 0))))
  let lam1 : ℂ := stalkCEquiv (vZ.toFun (A2.presheaf.germ ⊤ oSpec trivial
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (MvPolynomial.X 1))))
  let u0 : TangentVec sA2 oPt := mkTangent 0 lam0
  let w0 : TangentVec sA2 oPt := mkTangent 1 lam1
  let u : TangentVec sA2 (pPt ≫ pullback.fst fHom gHom) := castTangentVec hp_fst.symm u0
  let w : TangentVec sA2 (pPt ≫ pullback.snd fHom gHom) := castTangentVec hp_snd.symm w0
  refine ⟨u, w, ?_⟩
  let lhs0 : TangentVec sA2 ((pPt ≫ pullback.fst fHom gHom) ≫ fHom) :=
    { toFun := fun a =>
        (differential fHom hf_struct (pPt ≫ pullback.fst fHom gHom) u).toFun a +
        (castTangentVec (by rw [Category.assoc, Category.assoc, pullback.condition])
          (differential gHom hg_struct (pPt ≫ pullback.snd fHom gHom) w)).toFun a
      map_add := fun a b => by
        rw [(differential fHom hf_struct _ u).map_add,
          (castTangentVec _ (differential gHom hg_struct _ w)).map_add]
        abel
      map_mul := fun a b => by
        rw [(differential fHom hf_struct _ u).map_mul,
          (castTangentVec _ (differential gHom hg_struct _ w)).map_mul]
        ring
      map_const := fun c => by
        rw [(differential fHom hf_struct _ u).map_const,
          (castTangentVec _ (differential gHom hg_struct _ w)).map_const, add_zero] }
  let lhsZ : TangentVec sA2 oPt := castTangentVec hzf lhs0
  have heval_f : ∀ P : R,
      (castTangentVec hzf (differential fHom hf_struct (pPt ≫ pullback.fst fHom gHom) u)).toFun
        (A2.presheaf.germ ⊤ oSpec trivial
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv P)) =
      u0.toFun (A2.presheaf.germ ⊤ oSpec trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (fAlg P))) := by
    intro P
    rw [cast_diff_germ hp_fst fHom hf_struct hzf u0]
    have hnat : fHom.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv P) =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv (fAlg P) := by
      have := congrArg (fun m => m P)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom fAlg.toRingHom))
      exact this.symm
    rw [hnat]
  have heval_g : ∀ P : R,
      (castTangentVec hzf (castTangentVec (by rw [Category.assoc, Category.assoc, pullback.condition])
        (differential gHom hg_struct (pPt ≫ pullback.snd fHom gHom) w))).toFun
        (A2.presheaf.germ ⊤ oSpec trivial
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv P)) =
      w0.toFun (A2.presheaf.germ ⊤ oSpec trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (gAlg P))) := by
    intro P
    rw [castTangentVec_castTangentVec, cast_diff_germ hp_snd gHom hg_struct hzg w0]
    have hnat : gHom.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv P) =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv (gAlg P) := by
      have := congrArg (fun m => m P)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom gAlg.toRingHom))
      exact this.symm
    rw [hnat]
  have hEq : ∀ a, lhsZ.toFun a = vZ.toFun a := by
    have hcond : (pPt ≫ pullback.snd fHom gHom) ≫ gHom = (pPt ≫ pullback.fst fHom gHom) ≫ fHom := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    apply tangentVec_eq_of_X
    · change (castTangentVec hzf (differential fHom hf_struct (pPt ≫ pullback.fst fHom gHom) u)).toFun _ +
        (castTangentVec hzf (castTangentVec hcond
          (differential gHom hg_struct (pPt ≫ pullback.snd fHom gHom) w))).toFun _ = _
      rw [heval_f, heval_g]
      have hf0 : fAlg (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [fAlg]
      have hg0 : gAlg (MvPolynomial.X 0) = MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [gAlg]
      rw [hf0, hg0]
      change (mkTangent 0 lam0).toFun _ + (mkTangent 1 lam1).toFun _ = _
      rw [mkTangent_on_germ, mkTangent_on_germ]
      simp [MvPolynomial.pderiv_X, Derivation.leibniz, ev0, lam0]
    · change (castTangentVec hzf (differential fHom hf_struct (pPt ≫ pullback.fst fHom gHom) u)).toFun _ +
        (castTangentVec hzf (castTangentVec hcond
          (differential gHom hg_struct (pPt ≫ pullback.snd fHom gHom) w))).toFun _ = _
      rw [heval_f, heval_g]
      have hf1 : fAlg (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [fAlg]
      have hg1 : gAlg (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [gAlg]
      rw [hf1, hg1]
      change (mkTangent 0 lam0).toFun _ + (mkTangent 1 lam1).toFun _ = _
      rw [mkTangent_on_germ, mkTangent_on_germ]
      simp [MvPolynomial.pderiv_X, Derivation.leibniz, ev0, lam1]
  exact castTangentVec_eq_iff hzf lhs0 v hEq

private def RX : Type := R
private def RY : Type := R
private instance : CommRing RX := inferInstanceAs (CommRing R)
private instance : CommRing RY := inferInstanceAs (CommRing R)
private instance algRX : Algebra R RX := fAlg.toRingHom.toAlgebra
private instance algRY : Algebra R RY := gAlg.toRingHom.toAlgebra

private def toRX (P : R) : RX := P
private def toRY (P : R) : RY := P

private lemma no_dominant_component :
    ¬ ∃ C ∈ irreducibleComponents (↥(pullback fHom gHom)),
        pPt (pt0 ℂ) ∈ C ∧ Dense ((pullback.fst fHom gHom ≫ fHom).base '' C) := by
  rintro ⟨C, hC_comp, hpC, hC_dense⟩
  have hC_irred : IsIrreducible C := hC_comp.1
  let iso : pullback fHom gHom ≅ Spec (CommRingCat.of (RX ⊗[R] RY)) :=
    pullbackSpecIso R RX RY
  let C' : Set (PrimeSpectrum (RX ⊗[R] RY)) := iso.hom.base '' C
  have hC'_irred : IsIrreducible C' := hC_irred.image iso.hom.base iso.hom.base.hom.continuous.continuousOn
  let q : Ideal (RX ⊗[R] RY) := PrimeSpectrum.vanishingIdeal C'
  have hq_prime : q.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro h1
      have h1q : (1 : RX ⊗[R] RY) ∈ q := (Ideal.eq_top_iff_one q).mp h1
      have hmem : (1 : RX ⊗[R] RY) ∈ (iso.hom (pPt (pt0 ℂ))).asIdeal :=
        (PrimeSpectrum.mem_vanishingIdeal C' 1).mp h1q _ ⟨pPt (pt0 ℂ), hpC, rfl⟩
      exact (iso.hom (pPt (pt0 ℂ))).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
    · intro x y hxy
      by_contra h
      push Not at h
      obtain ⟨hx, hy⟩ := h
      rw [PrimeSpectrum.mem_vanishingIdeal] at hx hy
      push Not at hx hy
      obtain ⟨r₁, hr₁, hxr₁⟩ := hx
      obtain ⟨r₂, hr₂, hyr₂⟩ := hy
      have hne := hC'_irred.isPreirreducible
        (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum (RX ⊗[R] RY)))
        (PrimeSpectrum.basicOpen y : Set (PrimeSpectrum (RX ⊗[R] RY)))
        (PrimeSpectrum.basicOpen x).isOpen
        (PrimeSpectrum.basicOpen y).isOpen
        ⟨r₁, hr₁, hxr₁⟩ ⟨r₂, hr₂, hyr₂⟩
      rcases hne with ⟨r, hrC', hrx, hry⟩
      have hxyr : x * y ∈ r.asIdeal := (PrimeSpectrum.mem_vanishingIdeal C' (x * y)).mp hxy r hrC'
      rcases r.isPrime.mem_or_mem hxyr with hx' | hy'
      · exact hrx hx'
      · exact hry hy'
  let a : RX ⊗[R] RY := (1 : RX) ⊗ₜ[R] toRY (MvPolynomial.X 1)
  let b : RX ⊗[R] RY := toRX (MvPolynomial.X 1) ⊗ₜ[R] toRY (MvPolynomial.X 0) - 1
  have hab : a * b = 0 := by
    have h1 : (1 : RX) ⊗ₜ[R] (toRY (MvPolynomial.X 1) * toRY (MvPolynomial.X 0)) =
        toRX (MvPolynomial.X 0) ⊗ₜ[R] (1 : RY) := by
      have hRY : toRY (MvPolynomial.X 1) * toRY (MvPolynomial.X 0) =
          algebraMap R RY (MvPolynomial.X 0) := by
        change (MvPolynomial.X 1 : R) * MvPolynomial.X 0 = gAlg (MvPolynomial.X 0)
        simp [gAlg]
        exact mul_comm _ _
      have hRX : algebraMap R RX (MvPolynomial.X 0) = toRX (MvPolynomial.X 0) := by
        change fAlg (MvPolynomial.X 0) = MvPolynomial.X 0
        simp [fAlg]
      rw [hRY, ← hRX, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    have h2 : (toRX (MvPolynomial.X 1) * toRX (MvPolynomial.X 0)) ⊗ₜ[R] (1 : RY) = a := by
      have hRX : toRX (MvPolynomial.X 1) * toRX (MvPolynomial.X 0) =
          algebraMap R RX (MvPolynomial.X 1) := by
        change (MvPolynomial.X 1 : R) * MvPolynomial.X 0 = fAlg (MvPolynomial.X 1)
        simp [fAlg]
        exact mul_comm _ _
      have hRY : algebraMap R RY (MvPolynomial.X 1) = toRY (MvPolynomial.X 1) := by
        change gAlg (MvPolynomial.X 1) = MvPolynomial.X 1
        simp [gAlg]
      rw [hRX, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one, hRY]
    have h3 : a * (toRX (MvPolynomial.X 1) ⊗ₜ[R] toRY (MvPolynomial.X 0)) = a := by
      dsimp only [a]
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have hsplit : toRX (MvPolynomial.X 1) ⊗ₜ[R]
          (toRY (MvPolynomial.X 1) * toRY (MvPolynomial.X 0)) =
          (toRX (MvPolynomial.X 1) ⊗ₜ[R] (1 : RY)) *
          ((1 : RX) ⊗ₜ[R] (toRY (MvPolynomial.X 1) * toRY (MvPolynomial.X 0))) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsplit, h1, Algebra.TensorProduct.tmul_mul_tmul, mul_one, h2]
    dsimp [b]
    rw [mul_sub, mul_one, h3, sub_self]
  have ha_or_hb : a ∈ q ∨ b ∈ q := hq_prime.mem_or_mem (by rw [hab]; exact q.zero_mem)
  let inlHom : R →+* RX ⊗[R] RY :=
    (Algebra.TensorProduct.includeLeftRingHom : RX →+* RX ⊗[R] RY)
  let inrHom : R →+* RX ⊗[R] RY :=
    ((Algebra.TensorProduct.includeRight : RY →ₐ[R] RX ⊗[R] RY).toRingHom : RY →+* RX ⊗[R] RY)
  have hfst_iso : iso.inv ≫ pullback.fst fHom gHom = Spec.map (CommRingCat.ofHom inlHom) :=
    pullbackSpecIso_inv_fst R RX RY
  have hsnd_iso : iso.inv ≫ pullback.snd fHom gHom = Spec.map (CommRingCat.ofHom inrHom) :=
    pullbackSpecIso_inv_snd R RX RY
  have hb_not_mem : b ∉ q := by
    intro hbq
    have hb_at_p : b ∈ (iso.hom (pPt (pt0 ℂ))).asIdeal :=
      (PrimeSpectrum.mem_vanishingIdeal C' b).mp hbq _ ⟨pPt (pt0 ℂ), hpC, rfl⟩
    let _ : Algebra R ℂ := ev0.toRingHom.toAlgebra
    let evRX : RX →ₐ[R] ℂ :=
      { toRingHom := (ev0.toRingHom : R →+* ℂ)
        commutes' := fun P => ev0_comp_fAlg P }
    let evRY : RY →ₐ[R] ℂ :=
      { toRingHom := (ev0.toRingHom : R →+* ℂ)
        commutes' := fun P => ev0_comp_gAlg P }
    let evT : RX ⊗[R] RY →+* ℂ :=
      (Algebra.TensorProduct.lift evRX evRY (fun _ _ => Commute.all _ _)).toRingHom
    have hp_iso : pPt ≫ iso.hom = Spec.map (CommRingCat.ofHom evT) := by
      rw [← Iso.eq_comp_inv]
      apply pullback.hom_ext
      · rw [Category.assoc, hfst_iso, hp_fst, oPt, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro P
        change ev0 P = (Algebra.TensorProduct.lift evRX evRY (fun _ _ => Commute.all _ _))
          (toRX P ⊗ₜ[R] (1 : RY))
        rw [Algebra.TensorProduct.lift_tmul]
        simp [evRX, toRX]
        rfl
      · rw [Category.assoc, hsnd_iso, hp_snd, oPt, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro P
        change ev0 P = (Algebra.TensorProduct.lift evRX evRY (fun _ _ => Commute.all _ _))
          ((1 : RX) ⊗ₜ[R] toRY P)
        rw [Algebra.TensorProduct.lift_tmul]
        simp [evRY, toRY]
        rfl
    have hpt_eq : iso.hom (pPt (pt0 ℂ)) = PrimeSpectrum.comap evT (pt0 ℂ) :=
      congrArg (fun m : S0 ⟶ Spec (CommRingCat.of (RX ⊗[R] RY)) => m (pt0 ℂ)) hp_iso
    rw [hpt_eq] at hb_at_p
    have h0 : evT b = 0 := hb_at_p
    have hneg1 : evT b = -1 := by
      dsimp [b, evT]
      rw [map_sub, map_one, Algebra.TensorProduct.lift_tmul]
      change ev0 (MvPolynomial.X 1) * ev0 (MvPolynomial.X 0) - 1 = -1
      simp [ev0]
    rw [hneg1] at h0
    exact neg_ne_zero.mpr one_ne_zero h0
  have ha_mem : a ∈ q := ha_or_hb.resolve_right hb_not_mem
  let Z0 : Set ↥A2 := PrimeSpectrum.zeroLocus ({MvPolynomial.X (1 : Fin 2)} : Set R)
  have hsub : (pullback.fst fHom gHom ≫ fHom).base '' C ⊆ Z0 := by
    rintro _ ⟨r, hrC, rfl⟩
    have hcomp : iso.inv ≫ pullback.fst fHom gHom ≫ fHom =
        Spec.map (CommRingCat.ofHom (algebraMap R (RX ⊗[R] RY))) := by
      rw [← Category.assoc, hfst_iso, fHom, ← Spec.map_comp]
      rfl
    have hr_eq : (pullback.fst fHom gHom ≫ fHom) r =
        PrimeSpectrum.comap (algebraMap R (RX ⊗[R] RY)) (iso.hom r) := by
      have h1 := congrArg (fun m : Spec (CommRingCat.of (RX ⊗[R] RY)) ⟶ A2 => m (iso.hom r)) hcomp
      have h2 : iso.inv (iso.hom r) = r := by
        change (iso.hom ≫ iso.inv) r = r
        rw [iso.hom_inv_id]
        rfl
      have h3 : (iso.inv ≫ pullback.fst fHom gHom ≫ fHom) (iso.hom r) =
          (pullback.fst fHom gHom ≫ fHom) r := by
        change (pullback.fst fHom gHom ≫ fHom) (iso.inv (iso.hom r)) = _
        rw [h2]
      exact h3.symm.trans h1
    have hmem : MvPolynomial.X (1 : Fin 2) ∈ ((pullback.fst fHom gHom ≫ fHom) r).asIdeal := by
      rw [hr_eq]
      change algebraMap R (RX ⊗[R] RY) (MvPolynomial.X 1) ∈ (iso.hom r).asIdeal
      have halg_a : algebraMap R (RX ⊗[R] RY) (MvPolynomial.X 1) = a := by
        change (algebraMap R RX (MvPolynomial.X 1)) ⊗ₜ[R] (1 : RY) = a
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one]
        have hRY : algebraMap R RY (MvPolynomial.X 1) = toRY (MvPolynomial.X 1) := by
          change gAlg (MvPolynomial.X 1) = MvPolynomial.X 1; simp [gAlg]
        rw [hRY]
      rw [halg_a]
      exact (PrimeSpectrum.mem_vanishingIdeal C' a).mp ha_mem (iso.hom r) ⟨r, hrC, rfl⟩
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.singleton_subset_iff.mpr hmem)
  have hcl : (Set.univ : Set ↥A2) ⊆ Z0 := by
    rw [← hC_dense.closure_eq]
    exact closure_minimal hsub (PrimeSpectrum.isClosed_zeroLocus _)
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈
      PrimeSpectrum.zeroLocus ({MvPolynomial.X (1 : Fin 2)} : Set R) := hcl trivial
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hbot
  exact MvPolynomial.X_ne_zero (1 : Fin 2) hbot

private lemma main_proof : type_of% @OMA.S_mo_177983.main := by
  intro hall
  have : Smooth sA2 := smooth_sA2
  have : LocallyOfFiniteType sA2 := lft_sA2
  have h := hall ℂ A2 A2 A2 sA2 sA2 sA2 fHom gHom hf_struct hg_struct
    denseRange_fHom denseRange_gHom pPt hp_struct differential_surj
  exact no_dominant_component h

end

end OMA.S_mo_177983.Proof

theorem OMA.solution : type_of% @OMA.S_mo_177983.main :=
  OMA.S_mo_177983.Proof.main_proof
