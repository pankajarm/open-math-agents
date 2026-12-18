import OMAStatements.S_mo_353119

open MvPolynomial
open OMA.S_mo_353119

namespace OMA.P_mo_353119

private noncomputable def gen : FamilyRing 2 :=
  X 0 ^ 2 + C Polynomial.X * X 1 ^ 2

private noncomputable def targetIdeal : Ideal (FamilyRing 2) :=
  Ideal.span {gen}

private noncomputable def swapToPolyT : MvPolynomial (Fin 1) Base →+* Polynomial (Polynomial ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom Polynomial.C) (fun _ => Polynomial.C Polynomial.X)

private lemma swapToPolyT_injective : Function.Injective swapToPolyT := by
  intro f g hfg
  have h1 : ∀ (p : MvPolynomial (Fin 1) Base) (k m : ℕ),
      ((swapToPolyT p).coeff k).coeff m = (p.coeff (Finsupp.single 0 m)).coeff k := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro k m
      simp only [swapToPolyT, eval₂Hom_C, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        Polynomial.coeff_C, coeff_C]
      by_cases hm : m = 0
      · subst hm
        simp
      · have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 m := by
          intro h
          have := congrArg (fun x : Fin 1 →₀ ℕ => x 0) h
          simp [Finsupp.single_eq_same] at this
          exact hm this.symm
        simp [hm, hne]
    | add p q ihp ihq =>
      intro k m
      simp [map_add, ihp, ihq]
    | mul_X p i ih =>
      intro k m
      fin_cases i
      simp only [swapToPolyT, map_mul, eval₂Hom_X', Polynomial.coeff_mul_C]
      change ((swapToPolyT p).coeff k * Polynomial.X).coeff m =
        ((p * X 0).coeff (Finsupp.single 0 m)).coeff k
      by_cases hm : m = 0
      · subst hm
        simp [coeff_mul_X']
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        rw [Polynomial.coeff_mul_X, ih k m']
        have hsub : Finsupp.single (0 : Fin 1) (m' + 1) - Finsupp.single (0 : Fin 1) 1 =
            Finsupp.single (0 : Fin 1) m' := Finsupp.ext fun j => by
          fin_cases j
          simp only [Finsupp.coe_tsub, Pi.sub_apply]
          change (Finsupp.single (0 : Fin 1) (m' + 1)) 0 - (Finsupp.single (0 : Fin 1) 1) 0 =
            (Finsupp.single (0 : Fin 1) m') 0
          simp only [Finsupp.single_eq_same]
          omega
        rw [coeff_mul_X']
        simp [hsub]
  apply MvPolynomial.ext
  intro d
  apply Polynomial.ext
  intro k
  have hd : d = Finsupp.single 0 (d 0) := Finsupp.ext fun j => by
    fin_cases j
    simp [Finsupp.single_eq_same]
  rw [hd, ← h1 f k (d 0), ← h1 g k (d 0), hfg]

private lemma no_sq_eq_neg_t_x_sq (A B : MvPolynomial (Fin 1) Base)
    (h : A ^ 2 + C Polynomial.X * X 0 ^ 2 * B ^ 2 = 0) : B = 0 := by
  by_contra hB
  have hB' : swapToPolyT B ≠ 0 := fun h0 =>
    hB (swapToPolyT_injective (h0.trans (map_zero swapToPolyT).symm))
  have hmap := congrArg swapToPolyT h
  simp only [map_add, map_mul, map_pow, map_zero] at hmap
  have hCX : swapToPolyT (C Polynomial.X) = Polynomial.X := by
    simp [swapToPolyT]
  have hX0 : swapToPolyT (X 0) = Polynomial.C Polynomial.X := by
    simp [swapToPolyT]
  rw [hCX, hX0] at hmap
  have hA' : swapToPolyT A ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_add] at hmap
    have hX_ne : (Polynomial.X : Polynomial (Polynomial ℂ)) ≠ 0 := Polynomial.X_ne_zero
    have hCX_ne : (Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) ≠ 0 := by
      simp [Polynomial.X_ne_zero]
    have hmul_ne : Polynomial.X * (Polynomial.C Polynomial.X) ^ 2 * (swapToPolyT B) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hX_ne (pow_ne_zero 2 hCX_ne)) (pow_ne_zero 2 hB')
    exact hmul_ne hmap
  have hEq : (swapToPolyT A) ^ 2 = -(Polynomial.X * (Polynomial.C Polynomial.X) ^ 2 * (swapToPolyT B) ^ 2) :=
    eq_neg_of_add_eq_zero_left hmap
  have hdeg := congrArg Polynomial.natDegree hEq
  rw [Polynomial.natDegree_neg, Polynomial.natDegree_pow,
    Polynomial.natDegree_mul (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 (by simp))) (pow_ne_zero 2 hB'),
    Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 (by simp)),
    Polynomial.natDegree_X, ← Polynomial.C_pow, Polynomial.natDegree_C,
    Polynomial.natDegree_pow] at hdeg
  omega

private lemma targetIdeal_isPrime : targetIdeal.IsPrime := by
  let e : FamilyRing 2 ≃ₐ[Base] Polynomial (MvPolynomial (Fin 1) Base) :=
    MvPolynomial.finSuccEquiv Base 1
  let c0 : MvPolynomial (Fin 1) Base := C Polynomial.X * X 0 ^ 2
  let gPoly : Polynomial (MvPolynomial (Fin 1) Base) := Polynomial.X ^ 2 + Polynomial.C c0
  have he_gen : e gen = gPoly := by
    simp only [e, gen, gPoly, c0, MvPolynomial.finSuccEquiv_apply, map_add, map_mul, map_pow,
      eval₂Hom_X', eval₂Hom_C]
    rfl
  have hg_monic : gPoly.Monic := by
    have h1 : (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) Base)).Monic := Polynomial.monic_X_pow 2
    have hdeg : (Polynomial.C c0).degree < (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) Base)).degree := by
      calc (Polynomial.C c0).degree ≤ 0 := Polynomial.degree_C_le
        _ < 2 := by norm_num
        _ = (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) Base)).degree := by simp
    exact h1.add_of_left hdeg
  have hg_deg : gPoly.natDegree = 2 := by
    have hdeg : (Polynomial.C c0).natDegree < (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) Base)).natDegree := by
      simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]
  have hmem_iff : ∀ P : FamilyRing 2, P ∈ targetIdeal ↔ gPoly ∣ e P := by
    intro P
    rw [targetIdeal, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨Q, rfl⟩
      exact ⟨e Q, by rw [map_mul, he_gen]⟩
    · rintro ⟨Q, hQ⟩
      refine ⟨e.symm Q, ?_⟩
      apply e.injective
      rw [map_mul, he_gen, e.apply_symm_apply, hQ]
  have hmod : ∀ P : Polynomial (MvPolynomial (Fin 1) Base),
      ∃ A B : MvPolynomial (Fin 1) Base,
        gPoly ∣ (P - (Polynomial.C A + Polynomial.C B * Polynomial.X)) := by
    intro P
    let R := P %ₘ gPoly
    refine ⟨R.coeff 0, R.coeff 1, ?_⟩
    have hR_deg : R.natDegree < 2 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hlt := Polynomial.degree_modByMonic_lt P hg_monic
        rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hg_monic.ne_zero,
          hg_deg] at hlt
        exact_mod_cast hlt
    have hR_eq : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
      apply Polynomial.ext
      intro k
      rcases k with _ | _ | k
      · simp
      · simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
          Polynomial.coeff_X]
        have hgt : R.natDegree < k + 2 := by omega
        simpa using Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    rw [← hR_eq]
    refine ⟨P /ₘ gPoly, ?_⟩
    have hdiv := Polynomial.modByMonic_add_div P gPoly
    calc P - R = (R + gPoly * (P /ₘ gPoly)) - R := by rw [hdiv]
      _ = gPoly * (P /ₘ gPoly) := by ring
  have hlin_dvd : ∀ A B : MvPolynomial (Fin 1) Base,
      gPoly ∣ (Polynomial.C A + Polynomial.C B * Polynomial.X) → A = 0 ∧ B = 0 := by
    intro A B ⟨Q, hQ⟩
    have hQ0 : Q = 0 := by
      by_contra hQne
      have hdeg_rhs : (gPoly * Q).natDegree = 2 + Q.natDegree := by
        rw [hg_monic.natDegree_mul' hQne, hg_deg]
      have hdeg_lhs : (Polynomial.C A + Polynomial.C B * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      rw [← hQ] at hdeg_rhs
      omega
    rw [hQ0, mul_zero] at hQ
    have h0 := congrArg (fun p => p.coeff 0) hQ
    have h1 := congrArg (fun p => p.coeff 1) hQ
    simp at h0 h1
    exact ⟨h0, h1⟩
  constructor
  · intro htop
    have h1 : (1 : FamilyRing 2) ∈ targetIdeal := by rw [htop]; trivial
    rw [hmem_iff] at h1
    have h1' : gPoly ∣ (Polynomial.C (1 : MvPolynomial (Fin 1) Base) + Polynomial.C 0 * Polynomial.X) := by
      simpa using h1
    have ⟨h0, _⟩ := hlin_dvd 1 0 h1'
    exact one_ne_zero h0
  · intro P₁ P₂ hmul
    rw [hmem_iff] at hmul ⊢
    rw [map_mul] at hmul
    obtain ⟨A₁, B₁, h1⟩ := hmod (e P₁)
    obtain ⟨A₂, B₂, h2⟩ := hmod (e P₂)
    set L₁ := Polynomial.C A₁ + Polynomial.C B₁ * Polynomial.X
    set L₂ := Polynomial.C A₂ + Polynomial.C B₂ * Polynomial.X
    have hprod_dvd : gPoly ∣ (L₁ * L₂) := by
      have hsub : e P₁ * e P₂ - L₁ * L₂ = (e P₁ - L₁) * e P₂ + L₁ * (e P₂ - L₂) := by ring
      have hdvd_sub : gPoly ∣ (e P₁ * e P₂ - L₁ * L₂) := by
        rw [hsub]
        exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
      have : L₁ * L₂ = e P₁ * e P₂ - (e P₁ * e P₂ - L₁ * L₂) := by ring
      rw [this]
      exact dvd_sub hmul hdvd_sub
    have hrem_prod : L₁ * L₂ - (Polynomial.C (A₁ * A₂ - c0 * B₁ * B₂) +
        Polynomial.C (A₁ * B₂ + B₁ * A₂) * Polynomial.X) =
        gPoly * Polynomial.C (B₁ * B₂) := by
      simp only [L₁, L₂, gPoly, map_add, map_sub, map_mul]
      ring
    have hlin : gPoly ∣ (Polynomial.C (A₁ * A₂ - c0 * B₁ * B₂) +
        Polynomial.C (A₁ * B₂ + B₁ * A₂) * Polynomial.X) := by
      have : Polynomial.C (A₁ * A₂ - c0 * B₁ * B₂) +
          Polynomial.C (A₁ * B₂ + B₁ * A₂) * Polynomial.X =
          L₁ * L₂ - gPoly * Polynomial.C (B₁ * B₂) := by
        rw [← hrem_prod]; ring
      rw [this]
      exact dvd_sub hprod_dvd (dvd_mul_right _ _)
    obtain ⟨heq1, heq2⟩ := hlin_dvd _ _ hlin
    by_cases hB₁ : B₁ = 0
    · subst hB₁
      simp only [mul_zero, zero_mul, sub_zero, add_zero] at heq1 heq2
      by_cases hA₁ : A₁ = 0
      · left
        subst hA₁
        have h1' : gPoly ∣ e P₁ - 0 := by simpa [L₁] using h1
        rwa [show e P₁ - 0 = e P₁ by ring] at h1'
      · right
        have hA₂ : A₂ = 0 := (mul_eq_zero.mp heq1).resolve_left hA₁
        have hB₂ : B₂ = 0 := (mul_eq_zero.mp heq2).resolve_left hA₁
        rw [hmem_iff]
        have h2' : gPoly ∣ e P₂ - 0 := by simpa [L₂, hA₂, hB₂] using h2
        rwa [show e P₂ - 0 = e P₂ by ring] at h2'
    · have hcomb : B₂ * (A₁ ^ 2 + c0 * B₁ ^ 2) = 0 := by
        linear_combination -B₁ * heq1 + A₁ * heq2
      rcases mul_eq_zero.mp hcomb with hB₂ | hsq
      · right
        subst hB₂
        simp only [mul_zero, zero_add] at heq2
        have hA₂ : A₂ = 0 := (mul_eq_zero.mp heq2).resolve_left hB₁
        rw [hmem_iff]
        have h2' : gPoly ∣ e P₂ - 0 := by simpa [L₂, hA₂] using h2
        rwa [show e P₂ - 0 = e P₂ by ring] at h2'
      · exfalso
        exact hB₁ (no_sq_eq_neg_t_x_sq A₁ B₁ hsq)

private lemma fiber_targetIdeal (c : ℂ) :
    fiber targetIdeal c = Ideal.span {X 0 ^ 2 + C c * X 1 ^ 2} := by
  unfold fiber targetIdeal
  rw [Ideal.map_span, Set.image_singleton]
  congr 1
  simp [gen, map_add, map_mul, map_pow]

private lemma mod_self_of_deg_lt {R : Type*} [CommRing R] [Nontrivial R] {g p : Polynomial R}
    (hg : g.Monic) (hp : p.degree < g.degree) : p %ₘ g = p :=
  (Polynomial.modByMonic_eq_self_iff hg).mpr hp

set_option maxHeartbeats 400000 in
private lemma targetIdeal_free : Module.Free Base (FamilyRing 2 ⧸ targetIdeal) := by
  let e : FamilyRing 2 ≃ₐ[Base] Polynomial (MvPolynomial (Fin 1) Base) :=
    MvPolynomial.finSuccEquiv Base 1
  let c0 : MvPolynomial (Fin 1) Base := C Polynomial.X * X 0 ^ 2
  let gPoly : Polynomial (MvPolynomial (Fin 1) Base) := Polynomial.X ^ 2 + Polynomial.C c0
  have he_gen : e gen = gPoly := by
    simp only [e, gen, gPoly, c0, MvPolynomial.finSuccEquiv_apply, map_add, map_mul, map_pow,
      eval₂Hom_X', eval₂Hom_C]
    rfl
  have hg_monic : gPoly.Monic := by
    have h1 : (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) Base)).Monic := Polynomial.monic_X_pow 2
    have hdeg : (Polynomial.C c0).degree < (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) Base)).degree := by
      calc (Polynomial.C c0).degree ≤ 0 := Polynomial.degree_C_le
        _ < 2 := by norm_num
        _ = (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) Base)).degree := by simp
    exact h1.add_of_left hdeg
  have hg_deg : gPoly.natDegree = 2 := by
    have hdeg : (Polynomial.C c0).natDegree < (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) Base)).natDegree := by
      simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]
  have hmem_iff : ∀ P : FamilyRing 2, P ∈ targetIdeal ↔ gPoly ∣ e P := by
    intro P
    rw [targetIdeal, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨Q, rfl⟩; exact ⟨e Q, by rw [map_mul, he_gen]⟩
    · rintro ⟨Q, hQ⟩; refine ⟨e.symm Q, ?_⟩; apply e.injective; rw [map_mul, he_gen, e.apply_symm_apply, hQ]
  have hmul_mod_zero : ∀ Q : Polynomial (MvPolynomial (Fin 1) Base), (gPoly * Q) %ₘ gPoly = 0 := by
    intro Q
    have hdiv := Polynomial.modByMonic_add_div (gPoly * Q) gPoly
    have hrem_eq : (gPoly * Q) %ₘ gPoly = gPoly * (Q - (gPoly * Q) /ₘ gPoly) := by
      calc (gPoly * Q) %ₘ gPoly
          = (gPoly * Q) - gPoly * ((gPoly * Q) /ₘ gPoly) := by
              conv_lhs => rw [← add_sub_cancel_right ((gPoly * Q) %ₘ gPoly) (gPoly * ((gPoly * Q) /ₘ gPoly))]
              rw [hdiv]
        _ = gPoly * (Q - (gPoly * Q) /ₘ gPoly) := by ring
    by_cases hq0 : Q - (gPoly * Q) /ₘ gPoly = 0
    · rw [hrem_eq, hq0, mul_zero]
    · exfalso
      have hlt := Polynomial.degree_modByMonic_lt (gPoly * Q) hg_monic
      have hne : (gPoly * Q) %ₘ gPoly ≠ 0 := by
        rw [hrem_eq]
        exact mul_ne_zero hg_monic.ne_zero hq0
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hg_monic.ne_zero,
        hrem_eq, hg_monic.natDegree_mul' hq0] at hlt
      have : gPoly.natDegree + (Q - (gPoly * Q) /ₘ gPoly).natDegree < gPoly.natDegree := by
        exact_mod_cast hlt
      omega
  let toProd : FamilyRing 2 →ₗ[Base] MvPolynomial (Fin 1) Base × MvPolynomial (Fin 1) Base :=
    { toFun := fun P => ((e P %ₘ gPoly).coeff 0, (e P %ₘ gPoly).coeff 1)
      map_add' := fun P Q => by
        simp only [map_add, Polynomial.add_modByMonic, Polynomial.coeff_add, Prod.mk_add_mk]
      map_smul' := fun r P => by
        simp only [map_smul, RingHom.id_apply, Prod.smul_mk]
        have hsmul_eq : ∀ p : Polynomial (MvPolynomial (Fin 1) Base),
            r • p = Polynomial.C (C r) * p := fun p => by
          ext k
          simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        have hsmul : (r • e P) %ₘ gPoly = r • (e P %ₘ gPoly) := by
          rw [hsmul_eq, hsmul_eq]
          have h1 := Polynomial.modByMonic_add_div (e P) gPoly
          have h2 : Polynomial.C (C r) * e P =
              Polynomial.C (C r) * (e P %ₘ gPoly) + gPoly * (Polynomial.C (C r) * (e P /ₘ gPoly)) := by
            conv_lhs => rw [← h1]
            ring
          have hdeg_lt : (Polynomial.C (C r) * (e P %ₘ gPoly)).degree < gPoly.degree := by
            rw [← Polynomial.smul_eq_C_mul]
            exact (Polynomial.degree_smul_le (C r) _).trans_lt (Polynomial.degree_modByMonic_lt (e P) hg_monic)
          rw [h2, Polynomial.add_modByMonic, hmul_mod_zero, add_zero]
          exact mod_self_of_deg_lt hg_monic hdeg_lt
        rw [hsmul]
        simp [Polynomial.coeff_smul] }
  let fromProdLin : MvPolynomial (Fin 1) Base × MvPolynomial (Fin 1) Base →ₗ[Base] FamilyRing 2 :=
    { toFun := fun ab => e.symm (Polynomial.C ab.1 + Polynomial.C ab.2 * Polynomial.X)
      map_add' := fun a b => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]
        abel
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
        apply e.injective
        simp only [e.apply_symm_apply, map_smul]
        apply Polynomial.ext
        intro k
        rcases k with _ | _ | k <;> simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  let fromProd : MvPolynomial (Fin 1) Base × MvPolynomial (Fin 1) Base →ₗ[Base] FamilyRing 2 ⧸ targetIdeal :=
    (Ideal.Quotient.mkₐ Base targetIdeal).toLinearMap.comp fromProdLin
  have hker : targetIdeal.restrictScalars Base ≤ LinearMap.ker toProd := by
    intro P hP
    rw [LinearMap.mem_ker]
    obtain ⟨Q, hQ⟩ := (hmem_iff P).mp hP
    have hmod0 : e P %ₘ gPoly = 0 := by
      rw [hQ]
      exact hmul_mod_zero Q
    simp [toProd, hmod0]
  let liftToProd : (FamilyRing 2 ⧸ targetIdeal) →ₗ[Base]
      MvPolynomial (Fin 1) Base × MvPolynomial (Fin 1) Base :=
    Submodule.liftQ (targetIdeal.restrictScalars Base) toProd hker
  let linEquiv : (FamilyRing 2 ⧸ targetIdeal) ≃ₗ[Base]
      MvPolynomial (Fin 1) Base × MvPolynomial (Fin 1) Base :=
    { toFun := liftToProd
      invFun := fromProd
      map_add' := liftToProd.map_add
      map_smul' := liftToProd.map_smul
      left_inv := fun q => by
        obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk targetIdeal
            (e.symm (Polynomial.C ((e P %ₘ gPoly).coeff 0) +
              Polynomial.C ((e P %ₘ gPoly).coeff 1) * Polynomial.X)) =
          Ideal.Quotient.mk targetIdeal P
        rw [Ideal.Quotient.eq, hmem_iff, map_sub, e.apply_symm_apply]
        have hR_eq : e P %ₘ gPoly =
            Polynomial.C ((e P %ₘ gPoly).coeff 0) +
            Polynomial.C ((e P %ₘ gPoly).coeff 1) * Polynomial.X := by
          apply Polynomial.ext
          intro k
          rcases k with _ | _ | k
          · simp
          · simp
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
              Polynomial.coeff_X]
            by_cases h0 : e P %ₘ gPoly = 0
            · simp [h0]
            · have hlt := Polynomial.degree_modByMonic_lt (e P) hg_monic
              rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hg_monic.ne_zero,
                hg_deg] at hlt
              have hnat : (e P %ₘ gPoly).natDegree < 2 := by exact_mod_cast hlt
              simpa using Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (e P %ₘ gPoly).natDegree < k + 2)
        rw [← hR_eq]
        refine ⟨-(e P /ₘ gPoly), ?_⟩
        have hdiv := Polynomial.modByMonic_add_div (e P) gPoly
        calc e P %ₘ gPoly - e P
            = e P %ₘ gPoly - (e P %ₘ gPoly + gPoly * (e P /ₘ gPoly)) := by rw [hdiv]
          _ = gPoly * -(e P /ₘ gPoly) := by ring
      right_inv := fun ⟨A, B⟩ => by
        have hdeg : (Polynomial.C A + Polynomial.C B * Polynomial.X).degree < gPoly.degree := by
          rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]
          refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
          · exact Polynomial.degree_C_le.trans_lt (by norm_num)
          · calc (Polynomial.C B * Polynomial.X).degree
                ≤ (Polynomial.C B).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
              _ < 2 := by norm_num
        apply Prod.ext
        · change ((e (e.symm (Polynomial.C A + Polynomial.C B * Polynomial.X)) %ₘ gPoly).coeff 0) = A
          rw [e.apply_symm_apply, mod_self_of_deg_lt hg_monic hdeg]
          simp
        · change ((e (e.symm (Polynomial.C A + Polynomial.C B * Polynomial.X)) %ₘ gPoly).coeff 1) = B
          rw [e.apply_symm_apply, mod_self_of_deg_lt hg_monic hdeg]
          simp }
  exact Module.Free.of_equiv linEquiv.symm

end OMA.P_mo_353119

theorem OMA.solution : type_of% @OMA.S_mo_353119.main := by
  refine ⟨2, OMA.P_mo_353119.targetIdeal, ?_, ?_⟩
  · have hprime := OMA.P_mo_353119.targetIdeal_isPrime
    refine ⟨?_, hprime.isRadical, ?_, ?_⟩
    · -- IsHomogeneousIdeal
      unfold IsHomogeneousIdeal OMA.P_mo_353119.targetIdeal
      let _ : GradedAlgebra (homogeneousSubmodule (Fin 2) Base) := MvPolynomial.gradedAlgebra
      intro d P hP
      rw [Ideal.mem_span_singleton] at hP
      obtain ⟨Q, rfl⟩ := hP
      have hgen_hom : IsHomogeneous OMA.P_mo_353119.gen 2 := by
        have h1 : IsHomogeneous (X (0 : Fin 2) ^ 2 : FamilyRing 2) 2 := by
          simpa using (isHomogeneous_X Base (0 : Fin 2)).pow 2
        have h2 : IsHomogeneous (C Polynomial.X * X (1 : Fin 2) ^ 2 : FamilyRing 2) 2 := by
          simpa using (isHomogeneous_C (Fin 2) Polynomial.X).mul ((isHomogeneous_X Base (1 : Fin 2)).pow 2)
        exact h1.add h2
      have hQ_sum : Q = ∑ k ∈ Finset.range (Q.totalDegree + 1), homogeneousComponent k Q :=
        (sum_homogeneousComponent Q).symm
      have hprod_sum : OMA.P_mo_353119.gen * Q =
          ∑ k ∈ Finset.range (Q.totalDegree + 1), OMA.P_mo_353119.gen * homogeneousComponent k Q := by
        conv_lhs => rw [hQ_sum]
        rw [Finset.mul_sum]
      rw [hprod_sum]
      have hdec : (DirectSum.decompose (homogeneousSubmodule (Fin 2) Base)
          (∑ k ∈ Finset.range (Q.totalDegree + 1), OMA.P_mo_353119.gen * homogeneousComponent k Q) d : FamilyRing 2) =
          ∑ k ∈ Finset.range (Q.totalDegree + 1),
            (DirectSum.decompose (homogeneousSubmodule (Fin 2) Base)
              (OMA.P_mo_353119.gen * homogeneousComponent k Q) d : FamilyRing 2) := by
        rw [← DirectSum.decomposeAddEquiv_apply, map_sum]
        simp only [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum,
          DirectSum.decomposeAddEquiv_apply]
      rw [hdec]
      refine Ideal.sum_mem _ fun k _ => ?_
      have hterm_hom : OMA.P_mo_353119.gen * homogeneousComponent k Q ∈
          homogeneousSubmodule (Fin 2) Base (2 + k) := by
        rw [mem_homogeneousSubmodule]
        exact hgen_hom.mul (homogeneousComponent_isHomogeneous k Q)
      rw [DirectSum.decompose_of_mem _ hterm_hom]
      by_cases hdk : 2 + k = d
      · subst hdk
        simp only [DirectSum.of_eq_same]
        exact Ideal.mem_span_singleton.mpr ⟨homogeneousComponent k Q, rfl⟩
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdk), ZeroMemClass.coe_zero]
        exact Ideal.zero_mem _
    · -- Module.Flat Base (FamilyRing 2 ⧸ targetIdeal)
      have _ := OMA.P_mo_353119.targetIdeal_free
      infer_instance
    · -- Nonzero fibers are isomorphic
      intro c d hc hd
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (c / d)
      have hr_ne : r ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr
        exact div_ne_zero hc hd hr
      let f : FiberRing 2 →ₐ[ℂ] FiberRing 2 :=
        MvPolynomial.aeval ![X 0, C r * X 1]
      let g : FiberRing 2 →ₐ[ℂ] FiberRing 2 :=
        MvPolynomial.aeval ![X 0, C r⁻¹ * X 1]
      have hfg : f.comp g = AlgHom.id ℂ (FiberRing 2) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · simp [f, g]
        · change f (g (X 1)) = X 1
          simp only [f, g, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, aeval_C,
            MvPolynomial.algebraMap_eq]
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr_ne, map_one, one_mul]
      have hgf : g.comp f = AlgHom.id ℂ (FiberRing 2) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · simp [f, g]
        · change g (f (X 1)) = X 1
          simp only [f, g, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, aeval_C,
            MvPolynomial.algebraMap_eq]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hr_ne, map_one, one_mul]
      let eqv : FiberRing 2 ≃ₐ[ℂ] FiberRing 2 := AlgEquiv.ofAlgHom f g hfg hgf
      have hmap : (fiber OMA.P_mo_353119.targetIdeal d).map eqv.toRingHom =
          fiber OMA.P_mo_353119.targetIdeal c := by
        rw [OMA.P_mo_353119.fiber_targetIdeal c, OMA.P_mo_353119.fiber_targetIdeal d,
          Ideal.map_span, Set.image_singleton]
        congr 1; congr 1
        change f (X 0 ^ 2 + C d * X 1 ^ 2) = X 0 ^ 2 + C c * X 1 ^ 2
        simp only [f, map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, aeval_C, MvPolynomial.algebraMap_eq]
        have hdr : d * r ^ 2 = c := by
          rw [sq, ← hr, mul_div_cancel₀ c hd]
        rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, hdr]
      exact ⟨(Ideal.quotientEquivAlgOfEq ℂ hmap.symm).trans
        ((Ideal.quotientEquivAlg (fiber OMA.P_mo_353119.targetIdeal d)
          ((fiber OMA.P_mo_353119.targetIdeal d).map eqv.toRingHom) eqv rfl).symm)⟩
  · -- ¬ HasGroebnerFibers targetIdeal
    rintro ⟨J, K, _, hK_rad, _, ⟨e0⟩, _⟩
    have hf0 : fiber OMA.P_mo_353119.targetIdeal 0 = Ideal.span {X 0 ^ 2} := by
      rw [OMA.P_mo_353119.fiber_targetIdeal 0]
      simp
    let x0 : FiberRing 2 ⧸ fiber OMA.P_mo_353119.targetIdeal 0 :=
      Ideal.Quotient.mk _ (X 0)
    have hx0_sq : x0 ^ 2 = 0 := by
      change Ideal.Quotient.mk _ (X 0 ^ 2) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hf0]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hx0_ne : x0 ≠ 0 := by
      intro h0
      rw [Ideal.Quotient.eq_zero_iff_mem, hf0, Ideal.mem_span_singleton] at h0
      obtain ⟨Q, hQ⟩ := h0
      let ev : FiberRing 2 →+* Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
      have h1 := congrArg ev hQ
      simp only [ev, map_mul, map_pow, eval₂Hom_X', Matrix.cons_val_zero] at h1
      have h2 := congrArg (fun p : Polynomial ℂ => p.coeff 1) h1
      simp only [Polynomial.coeff_X_one, Polynomial.coeff_X_pow_mul'] at h2
      norm_num at h2
    have hex0_sq : (e0 x0) ^ 2 = 0 := by
      rw [← map_pow, hx0_sq, map_zero]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e0 x0)
    have hy_sq : y ^ 2 ∈ K := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, hy, hex0_sq]
    have hy_mem : y ∈ K := hK_rad ⟨2, hy_sq⟩
    have hex0_zero : e0 x0 = 0 := by
      rw [← hy, Ideal.Quotient.eq_zero_iff_mem]
      exact hy_mem
    exact hx0_ne (e0.injective (hex0_zero.trans (map_zero e0).symm))

