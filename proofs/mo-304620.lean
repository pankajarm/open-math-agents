import OMAStatements.S_mo_304620

open IsLocalRing
open OMA.S_mo_304620

private lemma residueImage_mono {U : Type*} [Field U] (V : ValuationSubring U)
    {A B : Subfield U} (hAB : A ≤ B) :
    residueImage V A ≤ residueImage V B := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨IsLocalRing.residue (V.comap B.subtype) ⟨⟨a.1.1, hAB a.1.2⟩, a.2⟩, ?_⟩
  simp only [ResidueField.map_residue]
  rfl

private lemma residue_finrank_le {U : Type*} [Field U] (V : ValuationSubring U)
    (A B : Subfield U) (hAB : A ≤ B)
    (hfin : letI := (Subfield.inclusion hAB).toAlgebra; FiniteDimensional A B) :
    letI := (Subfield.inclusion hAB).toAlgebra
    letI := (Subfield.inclusion (residueImage_mono V hAB)).toAlgebra
    Module.finrank (residueImage V A) (residueImage V B) ≤ Module.finrank A B := by
  letI : Algebra A B := (Subfield.inclusion hAB).toAlgebra
  letI : Algebra (residueImage V A) (residueImage V B) :=
    (Subfield.inclusion (residueImage_mono V hAB)).toAlgebra
  have hli_bound : ∀ {m : ℕ} (s : Fin m → residueImage V B),
      LinearIndependent (residueImage V A) s → m ≤ Module.finrank A B := by
    intro m s hs
    have hlift : ∀ i : Fin m, ∃ b : V.comap B.subtype,
        ResidueField.map (valuationRingMap V B.subtype) (IsLocalRing.residue _ b) = (s i).1 := by
      intro i
      obtain ⟨x, hx⟩ := (s i).2
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨b, hx⟩
    choose b hb using hlift
    have hliB : LinearIndependent A (fun i => (b i).1) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      by_contra hne
      push_neg at hne
      obtain ⟨i₀, hi₀⟩ := hne
      haveI : Nonempty (Fin m) := ⟨i₀⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
        (fun i => V.valuation (a i).1) Finset.univ_nonempty
      have haj : a j ≠ 0 := by
        intro h0
        have hle := hj i₀ (Finset.mem_univ i₀)
        rw [h0, ZeroMemClass.coe_zero, map_zero] at hle
        exact hi₀ (Subtype.ext (V.valuation.zero_iff.mp (le_antisymm hle zero_le')))
      have hcV : ∀ i : Fin m, ((a i / a j : A) : U) ∈ V := by
        intro i
        rw [← V.valuation_le_one_iff]
        change V.valuation ((a i : U) / (a j : U)) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ (hj i (Finset.mem_univ i)) zero_le'
      let c : Fin m → residueImage V A := fun i =>
        ⟨ResidueField.map (valuationRingMap V A.subtype)
          (IsLocalRing.residue _ ⟨a i / a j, hcV i⟩), ⟨_, rfl⟩⟩
      have hsumV : (∑ i : Fin m, (⟨((a i / a j : A) : U), hcV i⟩ : V) * ⟨(b i).1.1, (b i).2⟩) = 0 := by
        apply Subtype.ext
        push_cast
        have haU : (∑ i : Fin m, (a i : U) * (b i).1.1) = 0 := by
          have := congrArg (fun x : B => (x : U)) ha
          push_cast at this
          convert this using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rfl
        have hdiv : (∑ i : Fin m, (a i : U) / (a j : U) * (b i).1.1) =
            (∑ i : Fin m, (a i : U) * (b i).1.1) / (a j : U) := by
          rw [Finset.sum_div]
          congr 1; ext i; ring
        rw [hdiv, haU, zero_div]
      have hsumRes : ∑ i : Fin m, c i • s i = 0 := by
        apply Subtype.ext
        have hmap := congrArg (IsLocalRing.residue V) hsumV
        rw [map_zero, map_sum] at hmap
        convert hmap using 1
        · push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul]
          change (c i).1 * (s i).1 = _
          have hc_eq : (c i).1 = IsLocalRing.residue V ⟨((a i / a j : A) : U), hcV i⟩ := by
            simp [c, ResidueField.map_residue, valuationRingMap]
          have hs_eq : (s i).1 = IsLocalRing.residue V ⟨(b i).1.1, (b i).2⟩ := by
            rw [← hb i]; simp [ResidueField.map_residue, valuationRingMap]
          rw [hc_eq, hs_eq]
          rfl
        · rfl
      have hcj : c j = 1 := by
        apply Subtype.ext
        simp only [c, div_self haj, OneMemClass.coe_one, ResidueField.map_residue, valuationRingMap]
        exact map_one (IsLocalRing.residue V)
      have hzero := Fintype.linearIndependent_iff.mp hs c hsumRes j
      rw [hcj] at hzero
      exact one_ne_zero hzero
    have hcard := hliB.fintype_card_le_finrank
    simpa using hcard
  have hfin_res : FiniteDimensional (residueImage V A) (residueImage V B) := by
    let b := Module.Basis.ofVectorSpace (residueImage V A) (residueImage V B)
    have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex (residueImage V A) (residueImage V B)) := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      let f : Fin (Module.finrank A B + 1) ↪ Module.Basis.ofVectorSpaceIndex (residueImage V A) (residueImage V B) :=
        ⟨fun i => Infinite.natEmbedding _ i.1, fun i j h => Fin.ext ((Infinite.natEmbedding _).injective h)⟩
      have hli := b.linearIndependent.comp f f.injective
      have := hli_bound (b ∘ f) hli
      omega
    haveI := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex (residueImage V A) (residueImage V B))
    exact Module.Finite.of_basis b
  let b := Module.finBasis (residueImage V A) (residueImage V B)
  exact hli_bound b b.linearIndependent

private lemma residueImage_eq_of_dense {U Γ : Type*} [Field U]
    [LinearOrderedCommGroupWithZero Γ] [Valued U Γ]
    (A B : Subfield U) (hAB : A ≤ B) (hdense : (B : Set U) ⊆ closure (A : Set U)) :
    residueImage (Valued.v : Valuation U Γ).valuationSubring A =
      residueImage (Valued.v : Valuation U Γ).valuationSubring B := by
  let V := (Valued.v : Valuation U Γ).valuationSubring
  apply le_antisymm (residueImage_mono V hAB)
  rintro _ ⟨x, rfl⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hopen : {u : U | Valued.v (u - b.1.1) < 1} ∈ nhds b.1.1 := by
    rw [Valued.mem_nhds]
    refine ⟨1, fun u hu => ?_⟩
    simpa using hu
  have hcl : b.1.1 ∈ closure (A : Set U) := hdense b.1.2
  obtain ⟨a, ha_ball, haA⟩ := mem_closure_iff_nhds.mp hcl _ hopen
  have haV : a ∈ V := by
    show Valued.v a ≤ 1
    have h1 : a = (a - b.1.1) + b.1.1 := by ring
    rw [h1]
    exact (Valued.v.map_add _ _).trans (max_le (le_of_lt ha_ball) b.2)
  refine ⟨IsLocalRing.residue (V.comap A.subtype) ⟨⟨a, haA⟩, haV⟩, ?_⟩
  simp only [ResidueField.map_residue]
  change IsLocalRing.residue V ⟨a, haV⟩ = IsLocalRing.residue V ⟨b.1.1, b.2⟩
  rw [← sub_eq_zero, ← map_sub]
  rw [IsLocalRing.residue_eq_zero_iff]
  change (⟨a - b.1.1, _⟩ : V) ∈ IsLocalRing.maximalIdeal V
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have hmul : (a - b.1.1) * (u⁻¹ : Vˣ).1.1 = 1 := by
    have := congrArg (fun x : V => x.1) u.mul_inv
    simpa [hu] using this
  have h1 : Valued.v ((a - b.1.1) * (u⁻¹ : Vˣ).1.1) = 1 := by rw [hmul, map_one]
  rw [map_mul] at h1
  have hlt : Valued.v (a - b.1.1) * Valued.v (u⁻¹ : Vˣ).1.1 < 1 := by
    calc Valued.v (a - b.1.1) * Valued.v (u⁻¹ : Vˣ).1.1
        ≤ Valued.v (a - b.1.1) * 1 := mul_le_mul_of_nonneg_left (u⁻¹ : Vˣ).1.2 zero_le'
      _ = Valued.v (a - b.1.1) := mul_one _
      _ < 1 := ha_ball
  exact ne_of_lt hlt h1

private lemma mem_adjoin_simple_of_isIntegral {F E : Type*} [Field F] [Field E] [Algebra F E]
    {x y : E} (hx : IsIntegral F x) (hy : y ∈ IntermediateField.adjoin F ({x} : Set E)) :
    ∃ p : Polynomial F, Polynomial.aeval x p = y := by
  let e := IntermediateField.adjoinRootEquivAdjoin F hx
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (e.symm ⟨y, hy⟩)
  refine ⟨p, ?_⟩
  have h1 : e (AdjoinRoot.mk (minpoly F x) p) = ⟨y, hy⟩ := by rw [hp, e.apply_symm_apply]
  have h2 : (e (AdjoinRoot.mk (minpoly F x) p) : E) = y := congrArg Subtype.val h1
  rw [← h2]
  clear h1 h2 hp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      map_mul, map_pow]
    change (algebraMap F E) c * x ^ n =
      ((e (algebraMap F (AdjoinRoot (minpoly F x)) c) : IntermediateField.adjoin F ({x} : Set E)) : E) *
      ((e (AdjoinRoot.root (minpoly F x)) : IntermediateField.adjoin F ({x} : Set E)) : E) ^ n
    rw [AlgEquiv.commutes, IntermediateField.adjoinRootEquivAdjoin_apply_root]
    rfl

private lemma range_Z_le_range_C {Z L C U : Type*} [Field Z] [Field L] [Field C] [Field U]
    [Algebra Z L] [Algebra L U] [Algebra C U] [IsGalois C U]
    (e : (U ≃ₐ[C] U) ≃* (L ≃ₐ[Z] L))
    (he : ∀ (σ : U ≃ₐ[C] U) (x : L), algebraMap L U (e σ x) = σ (algebraMap L U x)) :
    ((algebraMap L U).comp (algebraMap Z L)).fieldRange ≤ (algebraMap C U).fieldRange := by
  classical
  rintro _ ⟨z, rfl⟩
  let u := algebraMap L U (algebraMap Z L z)
  have hint : IsIntegral C u := Algebra.IsIntegral.isIntegral u
  have hsep : (minpoly C u).Separable := IsGalois.to_isSeparable.isSeparable C u
  have hsp : ((minpoly C u).map (algebraMap C U)).Splits := Normal.splits IsGalois.to_normal u
  have hfix : ∀ σ : U ≃ₐ[C] U, σ u = u := by
    intro σ
    rw [← he σ (algebraMap Z L z), AlgEquiv.commutes]
  have hroot_eq : ∀ y : U, y ∈ (minpoly C u).rootSet U → y = u := by
    intro y hy
    have hinty : IsIntegral C y := Algebra.IsIntegral.isIntegral y
    have hmin : minpoly C y = minpoly C u :=
      minpoly.eq_of_root hint.isAlgebraic (Polynomial.mem_rootSet.mp hy).2
    let φ : IntermediateField.adjoin C ({u} : Set U) ≃ₐ[C]
        IntermediateField.adjoin C ({y} : Set U) :=
      (IntermediateField.adjoin.powerBasis hint).equivOfMinpoly
        (IntermediateField.adjoin.powerBasis hinty) (by
          rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
            ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective,
            ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective]
          exact hmin.symm)
    let σ : U ≃ₐ[C] U := φ.liftNormal U
    have h1 := AlgEquiv.liftNormal_commutes φ U ⟨u, IntermediateField.mem_adjoin_simple_self C u⟩
    have h2 : σ u = y := by
      have hφ : (φ ⟨u, IntermediateField.mem_adjoin_simple_self C u⟩ : U) = y := by
        have := (IntermediateField.adjoin.powerBasis hint).equivOfMinpoly_gen
          (IntermediateField.adjoin.powerBasis hinty) (by
            rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
              ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective,
              ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective]
            exact hmin.symm)
        simpa [φ, IntermediateField.AdjoinSimple.gen] using congrArg Subtype.val this
      simpa [σ, hφ] using h1
    rw [← h2, hfix σ]
  have hcard : (minpoly C u).natDegree = 1 := by
    have h1 : ((minpoly C u).rootSet U).ncard = (minpoly C u).natDegree := by
      rw [Polynomial.rootSet_def, Set.ncard_coe_finset,
        Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep.map)]
      simpa using hsp.natDegree_eq_card_roots.symm
    have h2 : (minpoly C u).rootSet U = {u} := by
      ext y
      simp only [Set.mem_singleton_iff]
      exact ⟨hroot_eq y, fun h => h ▸ (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hint)).mpr (minpoly.aeval C u)⟩
    rw [← h1, h2, Set.ncard_singleton]
  have hcoeff : u = algebraMap C U (-(minpoly C u).coeff 0) := by
    have hmon := minpoly.monic hint
    have hev := minpoly.aeval C u
    rw [Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hcard))] at hev
    rw [← hcard, hmon.coeff_natDegree] at hev
    simp only [map_add, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      map_one, one_mul] at hev
    rw [map_neg]
    linear_combination hev
  exact ⟨-(minpoly C u).coeff 0, hcoeff.symm⟩

private lemma adjoin_dense {Z L C U Γ : Type*} [Field Z] [Field L] [Field C] [Field U]
    [LinearOrderedCommGroupWithZero Γ] [Valued U Γ]
    [Algebra Z L] [Algebra L U] [Algebra C U] [IsGalois C U]
    (e : (U ≃ₐ[C] U) ≃* (L ≃ₐ[Z] L))
    (he : ∀ (σ : U ≃ₐ[C] U) (x : L), algebraMap L U (e σ x) = σ (algebraMap L U x))
    (hdense : Set.range (algebraMap C U) ⊆
      closure (Set.range ((algebraMap L U).comp (algebraMap Z L))))
    (x : L) :
    ((IntermediateField.adjoin C ({algebraMap L U x} : Set U)).toSubfield : Set U) ⊆
      closure (((IntermediateField.adjoin Z ({x} : Set L)).toSubfield.map (algebraMap L U) : Subfield U) : Set U) := by
  let S : Subring U := ((IntermediateField.adjoin Z ({x} : Set L)).toSubfield.map (algebraMap L U)).toSubring
  have hZ_sub : Set.range ((algebraMap L U).comp (algebraMap Z L)) ⊆ (S : Set U) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨algebraMap Z L z, IntermediateField.algebraMap_mem _ z, rfl⟩
  have hC_sub : Set.range (algebraMap C U) ⊆ (S.topologicalClosure : Set U) :=
    hdense.trans (closure_mono hZ_sub)
  have hx_sub : algebraMap L U x ∈ S.topologicalClosure :=
    subset_closure ⟨x, IntermediateField.mem_adjoin_simple_self Z x, rfl⟩
  intro u hu
  have hint : IsIntegral C (algebraMap L U x) := Algebra.IsIntegral.isIntegral _
  obtain ⟨p, rfl⟩ := mem_adjoin_simple_of_isIntegral hint hu
  clear hu
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact S.topologicalClosure.add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact S.topologicalClosure.mul_mem (hC_sub ⟨c, rfl⟩) (S.topologicalClosure.pow_mem hx_sub n)

private lemma adjoin_finrank_eq {Z L C U : Type*} [Field Z] [Field L] [Field C] [Field U]
    [Algebra Z L] [Algebra L U] [Algebra C U] [IsGalois Z L] [IsGalois C U]
    (e : (U ≃ₐ[C] U) ≃* (L ≃ₐ[Z] L))
    (he : ∀ (σ : U ≃ₐ[C] U) (x : L), algebraMap L U (e σ x) = σ (algebraMap L U x))
    (x : L) :
    Module.finrank C (IntermediateField.adjoin C ({algebraMap L U x} : Set U)) =
      Module.finrank Z (IntermediateField.adjoin Z ({x} : Set L)) := by
  classical
  have hintL : IsIntegral Z x := Algebra.IsIntegral.isIntegral x
  have hintU : IsIntegral C (algebraMap L U x) := Algebra.IsIntegral.isIntegral _
  rw [IntermediateField.adjoin.finrank hintU, IntermediateField.adjoin.finrank hintL]
  have hsepL : (minpoly Z x).Separable := IsGalois.to_isSeparable.isSeparable Z x
  have hsepU : (minpoly C (algebraMap L U x)).Separable :=
    IsGalois.to_isSeparable.isSeparable C (algebraMap L U x)
  have hspL : ((minpoly Z x).map (algebraMap Z L)).Splits := Normal.splits IsGalois.to_normal x
  have hspU : ((minpoly C (algebraMap L U x)).map (algebraMap C U)).Splits :=
    Normal.splits IsGalois.to_normal (algebraMap L U x)
  have hrootsL : ∀ y : L, y ∈ (minpoly Z x).rootSet L ↔ ∃ τ : L ≃ₐ[Z] L, τ x = y := by
    intro y
    constructor
    · intro hy
      have hinty : IsIntegral Z y := Algebra.IsIntegral.isIntegral y
      have hmin : minpoly Z y = minpoly Z x :=
        minpoly.eq_of_root hintL.isAlgebraic (Polynomial.mem_rootSet.mp hy).2
      let φ : IntermediateField.adjoin Z ({x} : Set L) ≃ₐ[Z]
          IntermediateField.adjoin Z ({y} : Set L) :=
        (IntermediateField.adjoin.powerBasis hintL).equivOfMinpoly
          (IntermediateField.adjoin.powerBasis hinty) (by
            rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
              ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective,
              ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective]
            exact hmin.symm)
      let τ : L ≃ₐ[Z] L := φ.liftNormal L
      refine ⟨τ, ?_⟩
      have h1 := AlgEquiv.liftNormal_commutes φ L
        ⟨x, IntermediateField.mem_adjoin_simple_self Z x⟩
      have hφ : (φ ⟨x, IntermediateField.mem_adjoin_simple_self Z x⟩ : L) = y := by
        have := (IntermediateField.adjoin.powerBasis hintL).equivOfMinpoly_gen
          (IntermediateField.adjoin.powerBasis hinty) (by
            rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
              ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective,
              ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective]
            exact hmin.symm)
        simpa [φ, IntermediateField.AdjoinSimple.gen] using congrArg Subtype.val this
      simpa [τ, hφ] using h1
    · rintro ⟨τ, rfl⟩
      rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hintL)]
      change Polynomial.aeval (τ.toAlgHom x) (minpoly Z x) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hrootsU : ∀ y : U, y ∈ (minpoly C (algebraMap L U x)).rootSet U ↔
      ∃ σ : U ≃ₐ[C] U, σ (algebraMap L U x) = y := by
    intro y
    constructor
    · intro hy
      have hinty : IsIntegral C y := Algebra.IsIntegral.isIntegral y
      have hmin : minpoly C y = minpoly C (algebraMap L U x) :=
        minpoly.eq_of_root hintU.isAlgebraic (Polynomial.mem_rootSet.mp hy).2
      let φ : IntermediateField.adjoin C ({algebraMap L U x} : Set U) ≃ₐ[C]
          IntermediateField.adjoin C ({y} : Set U) :=
        (IntermediateField.adjoin.powerBasis hintU).equivOfMinpoly
          (IntermediateField.adjoin.powerBasis hinty) (by
            rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
              ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective,
              ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective]
            exact hmin.symm)
      let σ : U ≃ₐ[C] U := φ.liftNormal U
      refine ⟨σ, ?_⟩
      have h1 := AlgEquiv.liftNormal_commutes φ U
        ⟨algebraMap L U x, IntermediateField.mem_adjoin_simple_self C _⟩
      have hφ : (φ ⟨algebraMap L U x, IntermediateField.mem_adjoin_simple_self C _⟩ : U) = y := by
        have := (IntermediateField.adjoin.powerBasis hintU).equivOfMinpoly_gen
          (IntermediateField.adjoin.powerBasis hinty) (by
            rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
              ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective,
              ← minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective]
            exact hmin.symm)
        simpa [φ, IntermediateField.AdjoinSimple.gen] using congrArg Subtype.val this
      simpa [σ, hφ] using h1
    · rintro ⟨σ, rfl⟩
      rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hintU)]
      change Polynomial.aeval (σ.toAlgHom (algebraMap L U x)) (minpoly C (algebraMap L U x)) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hbij : Set.BijOn (algebraMap L U) ((minpoly Z x).rootSet L)
      ((minpoly C (algebraMap L U x)).rootSet U) := by
    refine ⟨?_, (algebraMap L U).injective.injOn, ?_⟩
    · intro y hy
      obtain ⟨τ, rfl⟩ := (hrootsL y).mp hy
      rw [hrootsU]
      refine ⟨e.symm τ, ?_⟩
      rw [← he (e.symm τ) x, e.apply_symm_apply]
    · intro y hy
      obtain ⟨σ, rfl⟩ := (hrootsU y).mp hy
      refine ⟨e σ x, (hrootsL _).mpr ⟨e σ, rfl⟩, he σ x⟩
  have hcardL : ((minpoly Z x).rootSet L).ncard = (minpoly Z x).natDegree := by
    rw [Polynomial.rootSet_def, Set.ncard_coe_finset]
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsepL.map))]
    simpa using hspL.natDegree_eq_card_roots.symm
  have hcardU : ((minpoly C (algebraMap L U x)).rootSet U).ncard =
      (minpoly C (algebraMap L U x)).natDegree := by
    rw [Polynomial.rootSet_def, Set.ncard_coe_finset]
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsepU.map))]
    simpa using hspU.natDegree_eq_card_roots.symm
  rw [← hcardU, ← hcardL]
  exact (Set.ncard_congr (fun y _ => algebraMap L U y) (fun y hy => hbij.1 hy)
    (fun _ _ _ _ h => (algebraMap L U).injective h)
    (fun y hy => by obtain ⟨a, ha, rfl⟩ := hbij.2.2 hy; exact ⟨a, ha, rfl⟩)).symm

private lemma finrank_eq_of_semilinear {R S M N : Type*} [DivisionRing R] [DivisionRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (σ : R ≃+* S) [RingHomInvPair σ.toRingHom σ.symm.toRingHom]
    [RingHomInvPair σ.symm.toRingHom σ.toRingHom]
    (e : M ≃ₛₗ[σ.toRingHom] N) [FiniteDimensional R M] :
    Module.finrank S N = Module.finrank R M := by
  let b := Module.finBasis R M
  have hli : LinearIndependent S (fun i => e (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i, σ.symm (g i) • b i = 0 := by
      have := congrArg e.symm hg
      rw [map_zero, map_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e.symm.map_smulₛₗ, e.symm_apply_apply]
      rfl
    intro i
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => σ.symm (g j)) hg' i
    exact σ.symm.injective (by simpa using h0)
  have hsp : ⊤ ≤ Submodule.span S (Set.range (fun i => e (b i))) := by
    intro y _
    have hy : e.symm y ∈ Submodule.span R (Set.range b) := by
      rw [b.span_eq]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy ⊢
    obtain ⟨c, hc⟩ := hy
    refine ⟨c.mapRange σ (map_zero σ), ?_⟩
    have := congrArg e hc
    rw [e.apply_symm_apply] at this
    rw [Finsupp.sum_mapRange_index (by simp), ← this, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (e.map_smulₛₗ (c i) (b i)).symm
  have hb := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)
  simpa using hb

set_option maxHeartbeats 800000 in
private lemma finiteUnramified_of_le {C U : Type*} [Field C] [Field U] [Algebra C U]
    (V : ValuationSubring U) {M N : IntermediateField C U} (hMN : M ≤ N)
    (hN : FiniteUnramified V (RingHom.id U) N) :
    FiniteUnramified V (RingHom.id U) M := by
  obtain ⟨hfinN, hresCN, hdegN, hsepN⟩ := hN
  have : FiniteDimensional C N := hfinN
  let : Algebra M N := (IntermediateField.inclusion hMN).toAlgebra
  have : IsScalarTower C M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional C M := FiniteDimensional.left C M N
  have : FiniteDimensional M N := FiniteDimensional.right C M N
  refine ⟨inferInstance, ?_⟩
  have hC_M : ((RingHom.id U).comp (algebraMap C U)).fieldRange ≤ M.toSubfield.map (RingHom.id U) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap C U c, M.algebraMap_mem c, rfl⟩
  have hM_N : M.toSubfield.map (RingHom.id U) ≤ N.toSubfield.map (RingHom.id U) := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨m, hMN hm, rfl⟩
  have hres_CM : residueImage V ((RingHom.id U).comp (algebraMap C U)).fieldRange ≤
      residueImage V (M.toSubfield.map (RingHom.id U)) :=
    residueImage_mono V hC_M
  have hres_MN : residueImage V (M.toSubfield.map (RingHom.id U)) ≤
      residueImage V (N.toSubfield.map (RingHom.id U)) :=
    residueImage_mono V hM_N
  refine ⟨hres_CM, ?_, ?_⟩
  · let : Algebra (residueImage V ((RingHom.id U).comp (algebraMap C U)).fieldRange)
        (residueImage V (M.toSubfield.map (RingHom.id U))) :=
      (Subfield.inclusion hres_CM).toAlgebra
    let : Algebra (residueImage V (M.toSubfield.map (RingHom.id U)))
        (residueImage V (N.toSubfield.map (RingHom.id U))) :=
      (Subfield.inclusion hres_MN).toAlgebra
    let : Algebra (residueImage V ((RingHom.id U).comp (algebraMap C U)).fieldRange)
        (residueImage V (N.toSubfield.map (RingHom.id U))) :=
      (Subfield.inclusion hresCN).toAlgebra
    have : IsScalarTower
        (residueImage V ((RingHom.id U).comp (algebraMap C U)).fieldRange)
        (residueImage V (M.toSubfield.map (RingHom.id U)))
        (residueImage V (N.toSubfield.map (RingHom.id U))) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hmul_res := Module.finrank_mul_finrank
      (residueImage V ((RingHom.id U).comp (algebraMap C U)).fieldRange)
      (residueImage V (M.toSubfield.map (RingHom.id U)))
      (residueImage V (N.toSubfield.map (RingHom.id U)))
    have hmul_fld := Module.finrank_mul_finrank C M N
    have hle1 : Module.finrank
        (residueImage V ((RingHom.id U).comp (algebraMap C U)).fieldRange)
        (residueImage V (M.toSubfield.map (RingHom.id U))) ≤ Module.finrank C M := by
      letI := (Subfield.inclusion hC_M).toAlgebra
      let eC : C ≃+* ((RingHom.id U).comp (algebraMap C U)).fieldRange :=
        RingEquiv.ofBijective ((RingHom.id U).comp (algebraMap C U)).rangeRestrict
          ⟨fun x y h => (algebraMap C U).injective (congrArg Subtype.val h),
            fun ⟨_, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩
      have : RingHomInvPair eC.toRingHom eC.symm.toRingHom :=
        ⟨RingHom.ext fun x => eC.left_inv x, RingHom.ext fun x => eC.right_inv x⟩
      have : RingHomInvPair eC.symm.toRingHom eC.toRingHom :=
        ⟨RingHom.ext fun x => eC.right_inv x, RingHom.ext fun x => eC.left_inv x⟩
      let eM : M ≃ₛₗ[eC.toRingHom] (M.toSubfield.map (RingHom.id U)) :=
        { toFun := fun m => ⟨m.1, m.1, m.2, rfl⟩
          invFun := fun m => ⟨m.1, by obtain ⟨a, ha, h⟩ := m.2; exact h ▸ ha⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun c m => Subtype.ext (by simp [Algebra.smul_def, eC]; left; rfl) }
      have heq : Module.finrank ((RingHom.id U).comp (algebraMap C U)).fieldRange
          (M.toSubfield.map (RingHom.id U)) = Module.finrank C M :=
        finrank_eq_of_semilinear eC eM
      have hfin1 : FiniteDimensional ((RingHom.id U).comp (algebraMap C U)).fieldRange
          (M.toSubfield.map (RingHom.id U)) :=
        Module.finite_of_finrank_pos (by rw [heq]; exact Module.finrank_pos)
      exact (residue_finrank_le V _ _ hC_M hfin1).trans_eq heq
    have hle2 : Module.finrank
        (residueImage V (M.toSubfield.map (RingHom.id U)))
        (residueImage V (N.toSubfield.map (RingHom.id U))) ≤ Module.finrank M N := by
      letI := (Subfield.inclusion hM_N).toAlgebra
      let eM : M ≃+* (M.toSubfield.map (RingHom.id U)) :=
        { toFun := fun m => ⟨m.1, m.1, m.2, rfl⟩
          invFun := fun m => ⟨m.1, by obtain ⟨a, ha, h⟩ := m.2; exact h ▸ ha⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl }
      have : RingHomInvPair eM.toRingHom eM.symm.toRingHom :=
        ⟨RingHom.ext fun x => eM.left_inv x, RingHom.ext fun x => eM.right_inv x⟩
      have : RingHomInvPair eM.symm.toRingHom eM.toRingHom :=
        ⟨RingHom.ext fun x => eM.right_inv x, RingHom.ext fun x => eM.left_inv x⟩
      let eN : N ≃ₛₗ[eM.toRingHom] (N.toSubfield.map (RingHom.id U)) :=
        { toFun := fun n => ⟨n.1, n.1, n.2, rfl⟩
          invFun := fun n => ⟨n.1, by obtain ⟨a, ha, h⟩ := n.2; exact h ▸ ha⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have heq : Module.finrank (M.toSubfield.map (RingHom.id U))
          (N.toSubfield.map (RingHom.id U)) = Module.finrank M N :=
        finrank_eq_of_semilinear eM eN
      have hfin2 : FiniteDimensional (M.toSubfield.map (RingHom.id U))
          (N.toSubfield.map (RingHom.id U)) :=
        Module.finite_of_finrank_pos (by rw [heq]; exact Module.finrank_pos)
      exact (residue_finrank_le V _ _ hM_N hfin2).trans_eq heq
    have hpos2 : 0 < Module.finrank M N := Module.finrank_pos
    have hprod : Module.finrank
        (residueImage V ((RingHom.id U).comp (algebraMap C U)).fieldRange)
        (residueImage V (M.toSubfield.map (RingHom.id U))) *
        Module.finrank
        (residueImage V (M.toSubfield.map (RingHom.id U)))
        (residueImage V (N.toSubfield.map (RingHom.id U))) =
        Module.finrank C M * Module.finrank M N :=
      hmul_res.trans (hdegN.trans hmul_fld.symm)
    have haux : ∀ a b c d : ℕ, a ≤ c → b ≤ d → 0 < d → a * b = c * d → a = c := by
      intro a b c d h1 h2 h3 h4
      nlinarith
    exact haux _ _ _ _ hle1 hle2 hpos2 hprod
  · let := (Subfield.inclusion hres_CM).toAlgebra
    let := (Subfield.inclusion hres_MN).toAlgebra
    let := (Subfield.inclusion hresCN).toAlgebra
    have : IsScalarTower
        (residueImage V ((RingHom.id U).comp (algebraMap C U)).fieldRange)
        (residueImage V (M.toSubfield.map (RingHom.id U)))
        (residueImage V (N.toSubfield.map (RingHom.id U))) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Algebra.isSeparable_tower_bot_of_isSeparable
      (residueImage V ((RingHom.id U).comp (algebraMap C U)).fieldRange)
      (residueImage V (M.toSubfield.map (RingHom.id U)))
      (residueImage V (N.toSubfield.map (RingHom.id U)))

theorem OMA.solution : type_of% @OMA.S_mo_304620.main := by
  intro Z L C U Γ _ _ _ _ _ _ _ _ _ _ _ e he hdense J hmax
  let V := (Valued.v : Valuation U Γ).valuationSubring
  have hZ_le_C : ((algebraMap L U).comp (algebraMap Z L)).fieldRange ≤
      ((RingHom.id U).comp (algebraMap C U)).fieldRange :=
    range_Z_le_range_C e he
  have hres_ZC : residueImage V ((algebraMap L U).comp (algebraMap Z L)).fieldRange =
      residueImage V ((RingHom.id U).comp (algebraMap C U)).fieldRange :=
    residueImage_eq_of_dense _ _ hZ_le_C hdense
  have hfix_iff : ∀ x : L,
      x ∈ IntermediateField.fixedField (J.map e.toMonoidHom) ↔
        algebraMap L U x ∈ IntermediateField.fixedField J := by
    intro x
    constructor
    · intro hx ⟨σ, hσ⟩
      have h1 : e σ x = x := hx ⟨e σ, ⟨σ, hσ, rfl⟩⟩
      change σ (algebraMap L U x) = algebraMap L U x
      rw [← he σ x, h1]
    · rintro hx ⟨τ, σ, hσ, rfl⟩
      change e σ x = x
      apply (algebraMap L U).injective
      rw [he σ x]
      exact hx ⟨σ, hσ⟩
  constructor
  · -- Part 1: fixedField (J.map e) is Unramified over Z
    intro x hx
    have hxU : algebraMap L U x ∈ IntermediateField.fixedField J := (hfix_iff x).mp hx
    obtain ⟨N', hN'_le, hxN', hN'_unram⟩ := hmax.1 (algebraMap L U x) hxU
    have hCx_le : IntermediateField.adjoin C ({algebraMap L U x} : Set U) ≤ N' :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxN')
    have hCx_unram : FiniteUnramified V (RingHom.id U)
        (IntermediateField.adjoin C ({algebraMap L U x} : Set U)) :=
      finiteUnramified_of_le V hCx_le hN'_unram
    refine ⟨IntermediateField.adjoin Z ({x} : Set L),
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx),
      IntermediateField.mem_adjoin_simple_self Z x, ?_⟩
    have hZx_le_Cx : (IntermediateField.adjoin Z ({x} : Set L)).toSubfield.map (algebraMap L U) ≤
        (IntermediateField.adjoin C ({algebraMap L U x} : Set U)).toSubfield.map (RingHom.id U) := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨algebraMap L U y, ?_, rfl⟩
      have hintZ : IsIntegral Z x := Algebra.IsIntegral.isIntegral x
      obtain ⟨p, rfl⟩ := mem_adjoin_simple_of_isIntegral hintZ hy
      clear hy
      change algebraMap L U (Polynomial.aeval x p) ∈ IntermediateField.adjoin C ({algebraMap L U x} : Set U)
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | monomial n z =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow]
        have hzC : algebraMap L U (algebraMap Z L z) ∈ (algebraMap C U).fieldRange :=
          hZ_le_C ⟨z, rfl⟩
        obtain ⟨c, hc⟩ := hzC
        change algebraMap C U c = algebraMap L U (algebraMap Z L z) at hc
        rw [← hc]
        exact mul_mem (IntermediateField.algebraMap_mem _ c)
          (pow_mem (IntermediateField.mem_adjoin_simple_self C _) n)
    have hres_Zx : residueImage V ((IntermediateField.adjoin Z ({x} : Set L)).toSubfield.map (algebraMap L U)) =
        residueImage V ((IntermediateField.adjoin C ({algebraMap L U x} : Set U)).toSubfield.map (RingHom.id U)) :=
      residueImage_eq_of_dense _ _ hZx_le_Cx (fun _ ⟨_, ha, h⟩ => h ▸ adjoin_dense e he hdense x ha)
    refine ⟨IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), ?_⟩
    rw [hres_ZC, hres_Zx, ← adjoin_finrank_eq e he x]
    exact hCx_unram.2
  · -- Part 2: Every Unramified M over Z satisfies M ≤ fixedField (J.map e)
    intro M hM x hx
    obtain ⟨N, hNM, hxN, hN_unram⟩ := hM x hx
    have : FiniteDimensional Z N := hN_unram.1
    have : Algebra.IsSeparable Z N := Algebra.isSeparable_tower_bot_of_isSeparable Z N L
    obtain ⟨y, hy⟩ := Field.exists_primitive_element Z N
    have hN_eq : N = IntermediateField.adjoin Z ({(y : L)} : Set L) := by
      apply le_antisymm
      · intro a ha
        have hmem : (⟨a, ha⟩ : N) ∈ IntermediateField.adjoin Z ({y} : Set N) := by
          rw [hy]; trivial
        have hinty : IsIntegral Z y := Algebra.IsIntegral.isIntegral y
        obtain ⟨p, hp⟩ := mem_adjoin_simple_of_isIntegral hinty hmem
        have haeq : a = Polynomial.aeval (y : L) p := by
          have := congrArg (fun u : N => (u : L)) hp
          simpa using this.symm
        rw [haeq]
        clear hp haeq
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | monomial n z =>
          rw [Polynomial.aeval_monomial]
          exact mul_mem (IntermediateField.algebraMap_mem _ z)
            (pow_mem (IntermediateField.mem_adjoin_simple_self Z (y : L)) n)
      · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr y.2)
    have hZy_le_Cy : (IntermediateField.adjoin Z ({(y : L)} : Set L)).toSubfield.map (algebraMap L U) ≤
        (IntermediateField.adjoin C ({algebraMap L U y} : Set U)).toSubfield.map (RingHom.id U) := by
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨algebraMap L U a, ?_, rfl⟩
      have hintZ : IsIntegral Z (y : L) := Algebra.IsIntegral.isIntegral _
      obtain ⟨p, rfl⟩ := mem_adjoin_simple_of_isIntegral hintZ ha
      clear ha
      change algebraMap L U (Polynomial.aeval (y : L) p) ∈ IntermediateField.adjoin C ({algebraMap L U y} : Set U)
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | monomial n z =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow]
        obtain ⟨c, hc⟩ := hZ_le_C ⟨z, rfl⟩
        change algebraMap C U c = algebraMap L U (algebraMap Z L z) at hc
        rw [← hc]
        exact mul_mem (IntermediateField.algebraMap_mem _ c)
          (pow_mem (IntermediateField.mem_adjoin_simple_self C _) n)
    have hres_Zy : residueImage V ((IntermediateField.adjoin Z ({(y : L)} : Set L)).toSubfield.map (algebraMap L U)) =
        residueImage V ((IntermediateField.adjoin C ({algebraMap L U y} : Set U)).toSubfield.map (RingHom.id U)) :=
      residueImage_eq_of_dense _ _ hZy_le_Cy (fun _ ⟨_, ha, h⟩ => h ▸ adjoin_dense e he hdense y ha)
    have hCy_fin_unram : FiniteUnramified V (RingHom.id U)
        (IntermediateField.adjoin C ({algebraMap L U y} : Set U)) := by
      refine ⟨IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _), ?_⟩
      rw [← hres_ZC, ← hres_Zy, adjoin_finrank_eq e he y, ← hN_eq]
      exact hN_unram.2
    have hCy_unram : Unramified V (RingHom.id U)
        (IntermediateField.adjoin C ({algebraMap L U y} : Set U)) :=
      fun z hz => ⟨IntermediateField.adjoin C ({algebraMap L U y} : Set U), le_rfl, hz, hCy_fin_unram⟩
    have hCy_le_J : IntermediateField.adjoin C ({algebraMap L U y} : Set U) ≤
        IntermediateField.fixedField J := hmax.2 hCy_unram
    rw [hfix_iff]
    apply hCy_le_J
    have hxZy : x ∈ IntermediateField.adjoin Z ({(y : L)} : Set L) := hN_eq ▸ hxN
    obtain ⟨u, hu, heq⟩ := hZy_le_Cy ⟨x, hxZy, rfl⟩
    exact heq ▸ hu
