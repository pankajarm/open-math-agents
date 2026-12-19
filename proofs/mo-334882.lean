import OMAStatements.S_mo_334882

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace OMA.W48b

universe u

instance cz48 : CharZero (ULift.{u} ℚ) :=
  ⟨fun m n h => by simpa using congrArg ULift.down h⟩

abbrev Kf : Type u := AlgebraicClosure (ULift.{u} ℚ)
abbrev Ar : Type u := DualNumber Kf.{u}

noncomputable def ep : Ar.{u} := DualNumber.eps

noncomputable def gp : Ar.{u}[X] := X ^ 2 - C ep.{u}

lemma gp_monic : gp.{u}.Monic := monic_X_pow_sub_C _ (by norm_num)

lemma gp_degree : gp.{u}.degree = 2 := degree_X_pow_sub_C (by norm_num) _

instance fin48 : Module.Finite Kf.{u} Ar.{u} :=
  inferInstanceAs (Module.Finite Kf.{u} (Kf.{u} × Kf.{u}))

instance art48 : IsArtinianRing Ar.{u} := IsArtinianRing.of_finite Kf.{u} Ar.{u}

abbrev Br : Type u := AdjoinRoot gp.{u}

noncomputable def qq : Ar.{u} →ₐ[Kf.{u}] Kf.{u} := TrivSqZeroExt.fstHom Kf.{u} Kf.{u} Kf.{u}

lemma three_ne : (3 : Kf.{u}) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : Kf.{u}) = 0 := by exact_mod_cast h
  exact absurd (Nat.cast_eq_zero.mp this) (by norm_num)

noncomputable def cc : Kf.{u} := 2

lemma cc_ne : cc.{u} ≠ 0 := by
  unfold cc; exact two_ne_zero

lemma cc_sq_ne : cc.{u} ^ 2 ≠ 1 := by
  unfold cc; intro h
  apply three_ne.{u}
  linear_combination h

noncomputable def al : Ar.{u} →ₐ[Kf.{u}] Ar.{u} :=
  TrivSqZeroExt.map ((cc.{u} ^ 2) • (LinearMap.id : Kf.{u} →ₗ[Kf.{u}] Kf.{u}))
noncomputable def al' : Ar.{u} →ₐ[Kf.{u}] Ar.{u} :=
  TrivSqZeroExt.map ((cc.{u} ^ 2)⁻¹ • (LinearMap.id : Kf.{u} →ₗ[Kf.{u}] Kf.{u}))

noncomputable def ale : Ar.{u} ≃ₐ[Kf.{u}] Ar.{u} :=
  AlgEquiv.ofAlgHom al al'
    (AlgHom.ext fun x => TrivSqZeroExt.ext (by simp [al, al'])
      (by simp [al, al', mul_inv_cancel_left₀ (pow_ne_zero 2 cc_ne)]))
    (AlgHom.ext fun x => TrivSqZeroExt.ext (by simp [al, al'])
      (by simp [al, al', inv_mul_cancel_left₀ (pow_ne_zero 2 cc_ne)]))

lemma al_ep : al.{u} ep = algebraMap Kf.{u} Ar.{u} (cc ^ 2) * ep := by
  apply TrivSqZeroExt.ext <;> simp [al, ep, TrivSqZeroExt.algebraMap_eq_inl]

lemma al'_ep : al'.{u} ep = algebraMap Kf.{u} Ar.{u} ((cc ^ 2)⁻¹) * ep := by
  apply TrivSqZeroExt.ext <;> simp [al', ep, TrivSqZeroExt.algebraMap_eq_inl]

lemma root_sq : (AdjoinRoot.root gp.{u}) ^ 2 = AdjoinRoot.of gp.{u} ep := by
  have h : AdjoinRoot.mk gp.{u} (X ^ 2 - C ep) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h


lemma al_al' (a : Ar.{u}) : al (al' a) = a := by
  apply TrivSqZeroExt.ext
  · simp [al, al']
  · simp [al, al', mul_inv_cancel_left₀ (pow_ne_zero 2 cc_ne)]

lemma al'_al (a : Ar.{u}) : al' (al a) = a := by
  apply TrivSqZeroExt.ext
  · simp [al, al']
  · simp [al, al', inv_mul_cancel_left₀ (pow_ne_zero 2 cc_ne)]

noncomputable def sg : Br.{u} →+* Br.{u} :=
  AdjoinRoot.lift ((AdjoinRoot.of gp.{u}).comp (al.{u} : Ar.{u} →+* Ar.{u}))
    (AdjoinRoot.of gp.{u} (algebraMap Kf.{u} Ar.{u} cc) * AdjoinRoot.root gp.{u}) (by
      show eval₂ _ _ (X ^ 2 - C ep) = 0
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, mul_pow, root_sq]
      simp only [AlgHom.coe_toRingHom, al_ep, map_mul, map_pow]
      ring)

noncomputable def sg' : Br.{u} →+* Br.{u} :=
  AdjoinRoot.lift ((AdjoinRoot.of gp.{u}).comp (al'.{u} : Ar.{u} →+* Ar.{u}))
    (AdjoinRoot.of gp.{u} (algebraMap Kf.{u} Ar.{u} cc⁻¹) * AdjoinRoot.root gp.{u}) (by
      show eval₂ _ _ (X ^ 2 - C ep) = 0
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, mul_pow, root_sq]
      simp only [AlgHom.coe_toRingHom, al'_ep, map_mul]
      rw [← inv_pow, map_pow (algebraMap Kf.{u} Ar.{u}), map_pow (AdjoinRoot.of gp.{u})]
      ring)

lemma sg_of (a : Ar.{u}) : sg (AdjoinRoot.of gp a) = AdjoinRoot.of gp (al a) := by
  simp [sg, AdjoinRoot.lift_of]

lemma sg'_of (a : Ar.{u}) : sg' (AdjoinRoot.of gp a) = AdjoinRoot.of gp (al' a) := by
  simp [sg', AdjoinRoot.lift_of]

lemma sg_root : sg.{u} (AdjoinRoot.root gp) =
    AdjoinRoot.of gp.{u} (algebraMap Kf.{u} Ar.{u} cc) * AdjoinRoot.root gp.{u} := by
  simp [sg, AdjoinRoot.lift_root]

lemma sg'_root : sg'.{u} (AdjoinRoot.root gp) =
    AdjoinRoot.of gp.{u} (algebraMap Kf.{u} Ar.{u} cc⁻¹) * AdjoinRoot.root gp.{u} := by
  simp [sg', AdjoinRoot.lift_root]

noncomputable def sge : Br.{u} ≃+* Br.{u} :=
  RingEquiv.ofRingHom sg sg'
    (AdjoinRoot.ringHom_ext (RingHom.ext fun a => by simp [sg_of, sg'_of, al_al'])
      (by simp only [RingHom.comp_apply, RingHom.id_apply, sg'_root, map_mul, sg_of, sg_root,
            AlgHom.commutes]
          rw [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ cc_ne, map_one, map_one,
            one_mul]))
    (AdjoinRoot.ringHom_ext (RingHom.ext fun a => by simp [sg_of, sg'_of, al'_al])
      (by simp only [RingHom.comp_apply, RingHom.id_apply, sg'_root, map_mul, sg'_of, sg_root,
            AlgHom.commutes]
          rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ cc_ne, map_one, map_one,
            one_mul]))

noncomputable def rho : Br.{u} →+* Ar.{u} :=
  AdjoinRoot.lift ((algebraMap Kf.{u} Ar.{u}).comp (qq.{u} : Ar.{u} →+* Kf.{u}))
    DualNumber.eps (by
      show eval₂ _ _ (X ^ 2 - C ep) = 0
      rw [eval₂_sub, eval₂_X_pow, eval₂_C]
      simp [qq, ep, pow_two, DualNumber.eps_mul_eps])

lemma rho_of (a : Ar.{u}) : rho (AdjoinRoot.of gp a) = algebraMap Kf.{u} Ar.{u} (TrivSqZeroExt.fst a) := by
  simp [rho, AdjoinRoot.lift_of, qq]

lemma rho_root : rho.{u} (AdjoinRoot.root gp) = DualNumber.eps := by
  simp [rho, AdjoinRoot.lift_root]

lemma decomp48 (y : Br.{u}) : ∃ a b : Ar.{u},
    y = AdjoinRoot.of gp a + AdjoinRoot.of gp b * AdjoinRoot.root gp := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  have h1 : AdjoinRoot.mk gp (p %ₘ gp) = AdjoinRoot.mk gp p := by
    rw [← AdjoinRoot.modByMonicHom_mk gp_monic]; exact AdjoinRoot.mk_leftInverse gp_monic _
  have h2 : (p %ₘ gp).degree ≤ 1 := by
    have := degree_modByMonic_lt p gp_monic
    rw [gp_degree] at this
    exact Order.le_of_lt_succ this
  refine ⟨(p %ₘ gp).coeff 0, (p %ₘ gp).coeff 1, ?_⟩
  rw [← h1, eq_X_add_C_of_degree_le_one h2]
  simp only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, coeff_add, coeff_C_mul,
    coeff_X_zero, coeff_C_zero, coeff_X_one, coeff_C]
  simp; ring

lemma lin48 (a b : Ar.{u})
    (h : AdjoinRoot.of gp a + AdjoinRoot.of gp b * AdjoinRoot.root gp = 0) : a = 0 := by
  have h1 : AdjoinRoot.mk gp (C b * X + C a) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, add_comm]; exact h
  have h2 : (C b * X + C a) %ₘ gp = C b * X + C a :=
    (modByMonic_eq_self_iff gp_monic).mpr (by
      rw [gp_degree]; exact lt_of_le_of_lt degree_linear_le (by norm_num))
  have h3 : (C b * X + C a) %ₘ gp = 0 :=
    (modByMonic_eq_zero_iff_dvd gp_monic).mpr (AdjoinRoot.mk_eq_zero.mp h1)
  have := congrArg (coeff · 0) (h2.symm.trans h3)
  simpa using this


noncomputable def ff : CommRingCat.of Ar.{u} ⟶ CommRingCat.of Br.{u} :=
  CommRingCat.ofHom (algebraMap Ar.{u} Br.{u})
noncomputable def gg : CommRingCat.of Ar.{u} ⟶ CommRingCat.of Kf.{u} :=
  CommRingCat.ofHom qq.{u}.toRingHom

noncomputable def XX : Over (Scheme.Spec.obj (Opposite.op (CommRingCat.of Kf.{u}))) :=
  Over.mk (Spec.map (pushout.inr ff.{u} gg.{u}))

lemma flat48 : Flat (Spec.map ff.{u}) := by
  rw [Flat.SpecMap_iff]
  have : Module.Free Ar.{u} Br.{u} := gp_monic.free_adjoinRoot
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

noncomputable def FF :
    OMA.S_mo_334882.Family (Spec.map (CommRingCat.ofHom qq.{u}.toRingHom)) XX.{u} where
  obj := Over.mk (Spec.map ff.{u})
  flat := flat48
  hasMarking := ⟨Spec.map (pushout.inl ff gg), isPullback_SpecMap_pushout ff gg⟩

noncomputable def sgI : CommRingCat.of Br.{u} ≅ CommRingCat.of Br.{u} := sge.toCommRingCatIso
noncomputable def alI : CommRingCat.of Ar.{u} ≅ CommRingCat.of Ar.{u} :=
  ale.toRingEquiv.toCommRingCatIso

noncomputable def spI {R S : CommRingCat.{u}} (e : R ≅ S) : Spec S ≅ Spec R where
  hom := Spec.map e.hom
  inv := Spec.map e.inv
  hom_inv_id := by rw [← Spec.map_comp, e.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, e.hom_inv_id, Spec.map_id]

noncomputable def D1 :
    OMA.S_mo_334882.Deformation (Spec.map (CommRingCat.ofHom qq.{u}.toRingHom)) XX.{u} :=
  ⟨FF, Spec.map (pushout.inl ff gg), isPullback_SpecMap_pushout ff gg⟩

lemma comm_f : alI.{u}.hom ≫ ff = ff ≫ sgI.hom := by
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  simp [alI, sgI, ff, sge, AdjoinRoot.algebraMap_eq, sg_of, ale]

lemma comm_g : alI.{u}.hom ≫ gg = gg := by
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  simp [alI, gg, qq, ale, al]

noncomputable def D2 :
    OMA.S_mo_334882.Deformation (Spec.map (CommRingCat.ofHom qq.{u}.toRingHom)) XX.{u} :=
  ⟨FF, Spec.map (pushout.inl ff gg) ≫ Spec.map sgI.hom, by
    refine (isPullback_SpecMap_pushout ff gg).of_iso (Iso.refl _) (spI sgI)
      (Iso.refl _) (spI alI) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · simp [XX]
    · show Spec.map ff ≫ Spec.map alI.hom = Spec.map sgI.hom ≫ Spec.map ff
      rw [← Spec.map_comp, ← Spec.map_comp, comm_f]
    · show Spec.map gg ≫ Spec.map alI.hom = 𝟙 _ ≫ Spec.map gg
      rw [← Spec.map_comp, comm_g, Category.id_comp]⟩

theorem key48 : ¬ Function.Bijective
    (OMA.S_mo_334882.forget (Spec.map (CommRingCat.ofHom qq.{u}.toRingHom)) XX.{u}) := by
  intro hb
  have h1 : Quotient.mk (OMA.S_mo_334882.deformationIso _ XX.{u}) D1 = Quotient.mk _ D2 :=
    hb.1 rfl
  obtain ⟨e, he⟩ := Quotient.exact h1
  change Spec.map (pushout.inl ff gg) ≫ e.hom.left =
    Spec.map (pushout.inl ff gg) ≫ Spec.map sgI.hom at he
  have hw : e.hom.left ≫ Spec.map ff = Spec.map ff := Over.w e.hom
  let φ : CommRingCat.of Br.{u} ⟶ CommRingCat.of Br.{u} := Spec.preimage e.hom.left
  have hφ : Spec.map φ = e.hom.left := Spec.map_preimage _
  have h2 : ff ≫ φ = ff := Spec.map_injective (by rw [Spec.map_comp, hφ]; exact hw)
  have h3 : φ ≫ pushout.inl ff gg = sgI.hom ≫ pushout.inl ff gg :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp, hφ]; exact he)
  have hdesc : ff ≫ CommRingCat.ofHom rho =
      gg ≫ CommRingCat.ofHom (algebraMap Kf.{u} Ar.{u}) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    simp [ff, gg, rho_of, qq, AdjoinRoot.algebraMap_eq]
  have h4 : φ ≫ CommRingCat.ofHom rho = sgI.hom ≫ CommRingCat.ofHom rho := by
    have := congrArg (· ≫ pushout.desc _ _ hdesc) h3
    simp only [Category.assoc] at this
    rw [pushout.inl_desc] at this
    exact this
  have h5 : rho (φ.hom (AdjoinRoot.root gp)) = rho (sg (AdjoinRoot.root gp)) :=
    congrArg (fun t => t.hom (AdjoinRoot.root gp)) h4
  have h6 : ∀ a, φ.hom (AdjoinRoot.of gp a) = AdjoinRoot.of gp a := fun a =>
    congrArg (fun t => t.hom a) h2
  obtain ⟨a, b, hab⟩ := decomp48 (φ.hom (AdjoinRoot.root gp))
  have hy2 : (φ.hom (AdjoinRoot.root gp)) ^ 2 = AdjoinRoot.of gp ep := by
    rw [← map_pow, root_sq, h6]
  rw [hab] at h5 hy2
  rw [map_add, map_mul, rho_of, rho_of, rho_root, sg_root, map_mul, rho_of, rho_root] at h5
  have hfa : TrivSqZeroExt.fst a = 0 := by
    have := congrArg TrivSqZeroExt.fst h5
    simpa [TrivSqZeroExt.algebraMap_eq_inl] using this
  have hfb : TrivSqZeroExt.fst b = cc := by
    have := congrArg TrivSqZeroExt.snd h5
    simpa [TrivSqZeroExt.algebraMap_eq_inl] using this
  have hlin : AdjoinRoot.of gp (a ^ 2 + b ^ 2 * ep - ep) +
      AdjoinRoot.of gp (2 * a * b) * AdjoinRoot.root gp = 0 := by
    have : (AdjoinRoot.of gp a + AdjoinRoot.of gp b * AdjoinRoot.root gp) ^ 2 =
        AdjoinRoot.of gp (a ^ 2 + b ^ 2 * ep) +
          AdjoinRoot.of gp (2 * a * b) * AdjoinRoot.root gp := by
      rw [add_sq, mul_pow, root_sq]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [this] at hy2
    rw [map_sub, ← hy2]
    ring
  have h7 := lin48 _ _ hlin
  have h8 := congrArg TrivSqZeroExt.snd h7
  simp [ep, pow_two, hfa, hfb] at h8
  exact cc_sq_ne (by linear_combination h8)

end OMA.W48b

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334882.main) := by
  intro h
  exact OMA.W48b.key48 (h _ _ _ _)
