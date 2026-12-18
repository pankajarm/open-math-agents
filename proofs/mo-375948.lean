import OMAStatements.S_mo_375948

open Polynomial

namespace OMA.S_mo_375948

noncomputable section

-- ============================================================================
-- Section 1: Basic polynomial identities for universal spectral polynomials
-- ============================================================================

private lemma degree_sum_evalSpecPoly_lt {R : Type} [CommRing R] {n : ℕ} (s : Fin n → R)
    (t : Finset (Fin n)) :
    (∑ i ∈ t, Polynomial.C (s i) * Polynomial.X ^ i.1).degree < (n : WithBot ℕ) := by
  induction t using Finset.induction_on with
  | empty => simp [WithBot.bot_lt_coe]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    rw [max_lt_iff]
    refine ⟨?_, ih⟩
    calc (Polynomial.C (s a) * Polynomial.X ^ a.1).degree
        ≤ (Polynomial.C (s a)).degree + (Polynomial.X ^ a.1).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (a.1 : WithBot ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le a.1)
      _ = (a.1 : WithBot ℕ) := zero_add _
      _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr a.2

private lemma evalSpecPoly_monic {R : Type} [CommRing R] {n : ℕ} (s : Fin n → R) :
    (evalSpecPoly s).Monic := by
  by_cases hnt : Nontrivial R
  · rw [evalSpecPoly]
    apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow n)
    rw [Polynomial.degree_X_pow]
    exact degree_sum_evalSpecPoly_lt s Finset.univ
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

private lemma evalSpecPoly_natDegree {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} (s : Fin n → R) :
    (evalSpecPoly s).natDegree = n := by
  rw [evalSpecPoly]
  have hlt : (∑ i : Fin n, Polynomial.C (s i) * Polynomial.X ^ i.1).degree <
      (Polynomial.X ^ n : Polynomial R).degree := by
    rw [Polynomial.degree_X_pow]
    exact degree_sum_evalSpecPoly_lt s Finset.univ
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private lemma evalSpecPoly_coeff {R : Type} [CommRing R] {n : ℕ} (s : Fin n → R) (k : Fin n) :
    (evalSpecPoly s).coeff k.1 = s k := by
  simp only [evalSpecPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    if_neg (ne_of_lt k.2), zero_add, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    have hne : k.1 ≠ i.1 := fun h => hi (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma univSpecPoly_eq_evalSpecPoly (R : Type) [CommRing R] (n : ℕ) :
    univSpecPoly R n = evalSpecPoly (fun i : Fin n => MvPolynomial.X (R := R) i) := rfl

private lemma leftFactorPoly_eq_evalSpecPoly (R : Type) [CommRing R] (a b : ℕ) :
    leftFactorPoly R a b =
      evalSpecPoly (fun i : Fin a => MvPolynomial.X (R := R) (Sum.inl i : Fin a ⊕ Fin b)) := rfl

private lemma rightFactorPoly_eq_evalSpecPoly (R : Type) [CommRing R] (a b : ℕ) :
    rightFactorPoly R a b =
      evalSpecPoly (fun j : Fin b => MvPolynomial.X (R := R) (Sum.inr j : Fin a ⊕ Fin b)) := rfl

private lemma monic_eq_evalSpecPoly {R : Type} [CommRing R] {n : ℕ} (p : Polynomial R)
    (hm : p.Monic) (hd : p.natDegree = n) :
    p = evalSpecPoly (fun i : Fin n => p.coeff i.1) := by
  ext k
  by_cases hk : k < n
  · exact (evalSpecPoly_coeff (fun i : Fin n => p.coeff i.1) ⟨k, hk⟩).symm
  · by_cases hkeq : k = n
    · rw [hkeq, ← hd, hm.coeff_natDegree, hd]
      simp only [evalSpecPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      have h0 : ∑ i : Fin n, p.coeff i.1 * (if n = i.1 then (1 : R) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        simp [ne_of_gt i.2]
      rw [h0, add_zero]
    · have hgt : n < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd ▸ hgt)]
      simp only [evalSpecPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        if_neg (ne_of_gt hgt), zero_add, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
      symm
      apply Finset.sum_eq_zero; intro i _
      have hne : k ≠ i.1 := by have := i.2; omega
      simp [hne]

private lemma map_univSpecPoly_factorRingHom (R : Type) [CommRing R] (a b : ℕ) :
    (univSpecPoly R (a + b)).map (factorRingHom R a b) =
      leftFactorPoly R a b * rightFactorPoly R a b := by
  have hmL : (leftFactorPoly R a b).Monic := evalSpecPoly_monic _
  have hmR : (rightFactorPoly R a b).Monic := evalSpecPoly_monic _
  have hmLR : (leftFactorPoly R a b * rightFactorPoly R a b).Monic := hmL.mul hmR
  have hmap : (univSpecPoly R (a + b)).map (factorRingHom R a b) =
      evalSpecPoly (fun k : Fin (a + b) =>
        (leftFactorPoly R a b * rightFactorPoly R a b).coeff k.1) := by
    rw [univSpecPoly, evalSpecPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 2
    exact MvPolynomial.aeval_X _ k
  rw [hmap]
  by_cases hnt : Nontrivial (MvPolynomial (Fin a ⊕ Fin b) R)
  · have hdLR : (leftFactorPoly R a b * rightFactorPoly R a b).natDegree = a + b := by
      rw [hmL.natDegree_mul hmR, leftFactorPoly_eq_evalSpecPoly, rightFactorPoly_eq_evalSpecPoly,
        evalSpecPoly_natDegree, evalSpecPoly_natDegree]
    exact (monic_eq_evalSpecPoly _ hmLR hdLR).symm
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

private lemma map_univSpecPoly_factorRingHomEq (R : Type) [CommRing R] {a b n : ℕ}
    (h : a + b = n) :
    (univSpecPoly R n).map (factorRingHomEq R h) =
      leftFactorPoly R a b * rightFactorPoly R a b := by
  subst h
  have heq : factorRingHomEq R rfl = factorRingHom R a b := by
    ext x
    · simp [factorRingHomEq, factorRingHom]
    · simp [factorRingHomEq, factorRingHom]
  rw [heq]
  exact map_univSpecPoly_factorRingHom R a b

-- ============================================================================
-- Section 2: Part 1 — Integrality and Zariski openness of irreducible locus
-- ============================================================================

private lemma factorRingHom_isIntegral (R : Type) [CommRing R] (a b : ℕ) :
    (factorRingHom R a b).IsIntegral := by
  letI : Algebra (MvPolynomial (Fin (a + b)) R) (MvPolynomial (Fin a ⊕ Fin b) R) :=
    (factorRingHom R a b).toAlgebra
  have hprod : Polynomial.map (algebraMap (MvPolynomial (Fin (a + b)) R)
      (MvPolynomial (Fin a ⊕ Fin b) R)) (univSpecPoly R (a + b)) =
      leftFactorPoly R a b * rightFactorPoly R a b :=
    map_univSpecPoly_factorRingHom R a b
  have hmL : (leftFactorPoly R a b).Monic := evalSpecPoly_monic _
  have hmR : (rightFactorPoly R a b).Monic := evalSpecPoly_monic _
  have hL_int : ∀ i : Fin a, IsIntegral (MvPolynomial (Fin (a + b)) R)
      (MvPolynomial.X (R := R) (Sum.inl i : Fin a ⊕ Fin b)) := by
    intro i
    have hdvd : leftFactorPoly R a b ∣ Polynomial.map (algebraMap (MvPolynomial (Fin (a + b)) R)
        (MvPolynomial (Fin a ⊕ Fin b) R)) (univSpecPoly R (a + b)) :=
      ⟨rightFactorPoly R a b, hprod⟩
    have hc := isIntegral_coeff_of_dvd (univSpecPoly R (a + b)) (leftFactorPoly R a b)
      (evalSpecPoly_monic _) hmL hdvd i.1
    rwa [leftFactorPoly_eq_evalSpecPoly, evalSpecPoly_coeff] at hc
  have hR_int : ∀ j : Fin b, IsIntegral (MvPolynomial (Fin (a + b)) R)
      (MvPolynomial.X (R := R) (Sum.inr j : Fin a ⊕ Fin b)) := by
    intro j
    have hdvd : rightFactorPoly R a b ∣ Polynomial.map (algebraMap (MvPolynomial (Fin (a + b)) R)
        (MvPolynomial (Fin a ⊕ Fin b) R)) (univSpecPoly R (a + b)) :=
      ⟨leftFactorPoly R a b, by rw [mul_comm, hprod]⟩
    have hc := isIntegral_coeff_of_dvd (univSpecPoly R (a + b)) (rightFactorPoly R a b)
      (evalSpecPoly_monic _) hmR hdvd j.1
    rwa [rightFactorPoly_eq_evalSpecPoly, evalSpecPoly_coeff] at hc
  intro p
  change IsIntegral (MvPolynomial (Fin (a + b)) R) p
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hC : MvPolynomial.C r =
        algebraMap (MvPolynomial (Fin (a + b)) R) (MvPolynomial (Fin a ⊕ Fin b) R)
          (MvPolynomial.C r) := by
      change MvPolynomial.C r = factorRingHom R a b (MvPolynomial.C r)
      simp [factorRingHom]
    rw [hC]
    exact isIntegral_algebraMap
  | add p q hp hq => exact IsIntegral.add hp hq
  | mul_X p v hp =>
    cases v with
    | inl i => exact IsIntegral.mul hp (hL_int i)
    | inr j => exact IsIntegral.mul hp (hR_int j)

private lemma factorRingHomEq_isIntegral (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) :
    (factorRingHomEq R h).IsIntegral := by
  subst h
  have heq : factorRingHomEq R rfl = factorRingHom R a b := by
    ext x
    · simp [factorRingHomEq, factorRingHom]
    · simp [factorRingHomEq, factorRingHom]
  rw [heq]
  exact factorRingHom_isIntegral R a b

private lemma isOpen_reducibleLocus_compl (R : Type) [CommRing R] (n : ℕ) :
    IsOpen (reducibleLocus R n)ᶜ := by
  rw [isOpen_compl_iff, reducibleLocus]
  haveI : Finite { a : ℕ // 1 ≤ a ∧ a < n } :=
    Finite.of_injective (fun a : { a : ℕ // 1 ≤ a ∧ a < n } => (⟨a.1, a.2.2⟩ : Fin n))
      (fun a b h => Subtype.ext (congrArg Fin.val h))
  apply isClosed_iUnion_of_finite
  intro a
  rw [← Set.image_univ]
  exact PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (factorRingHomEq_isIntegral R (Nat.add_sub_of_le (Nat.le_of_lt a.2.2))) _ isClosed_univ

-- ============================================================================
-- Section 3: Part 2 — Exact factorization characterization
-- ============================================================================

private lemma comap_mem_reducibleLocus (R K : Type) [CommRing R] [Field K] (n : ℕ)
    (φ : MvPolynomial (Fin n) R →+* K) (f g : Polynomial K)
    (hf : f.Monic) (hg : g.Monic) (hfa : 1 ≤ f.natDegree) (hgb : 1 ≤ g.natDegree)
    (hfg : (univSpecPoly R n).map φ = f * g) :
    PrimeSpectrum.comap φ ⟨⊥, Ideal.isPrime_bot⟩ ∈ reducibleLocus R n := by
  set a := f.natDegree
  set b := g.natDegree
  have hdeg_map : ((univSpecPoly R n).map φ).natDegree = n := by
    have hmap : (univSpecPoly R n).map φ = evalSpecPoly (fun i : Fin n => φ (MvPolynomial.X i)) := by
      simp [univSpecPoly, evalSpecPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    rw [hmap, evalSpecPoly_natDegree]
  have hab : a + b = n := by
    rw [← hdeg_map, hfg, hf.natDegree_mul hg]
  have ha_lt : a < n := by omega
  let aSub : { a : ℕ // 1 ≤ a ∧ a < n } := ⟨a, hfa, ha_lt⟩
  have hsub : n - a = b := by omega
  let ψ : MvPolynomial (Fin a ⊕ Fin (n - a)) R →+* K :=
    MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C)
      (Sum.elim (fun i : Fin a => f.coeff i.1) (fun j : Fin (n - a) => g.coeff j.1))
  have hmapL : (leftFactorPoly R a (n - a)).map ψ = f := by
    have h1 : (leftFactorPoly R a (n - a)).map ψ = evalSpecPoly (fun i : Fin a => f.coeff i.1) := by
      simp [leftFactorPoly, evalSpecPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, ψ]
    rw [h1]
    exact (monic_eq_evalSpecPoly f hf rfl).symm
  have hmapR : (rightFactorPoly R a (n - a)).map ψ = g := by
    have h1 : (rightFactorPoly R a (n - a)).map ψ =
        evalSpecPoly (fun j : Fin (n - a) => g.coeff j.1) := by
      simp [rightFactorPoly, evalSpecPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, ψ]
    rw [h1]
    exact (monic_eq_evalSpecPoly g hg hsub.symm).symm
  have hcomp : ψ.comp (factorRingHomEq R (Nat.add_sub_of_le (Nat.le_of_lt aSub.2.2))) = φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [factorRingHomEq, factorRingHom, ψ]
    · intro k
      have hpoly : (univSpecPoly R n).map (ψ.comp (factorRingHomEq R (Nat.add_sub_of_le (Nat.le_of_lt aSub.2.2)))) =
          (univSpecPoly R n).map φ := by
        rw [← Polynomial.map_map, map_univSpecPoly_factorRingHomEq, Polynomial.map_mul,
          hmapL, hmapR, hfg]
      have hc := congrArg (fun p : Polynomial K => p.coeff k.1) hpoly
      simp only [Polynomial.coeff_map, univSpecPoly_eq_evalSpecPoly, evalSpecPoly_coeff] at hc
      exact hc
  rw [reducibleLocus, Set.mem_iUnion]
  refine ⟨aSub, PrimeSpectrum.comap ψ ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, hcomp]

-- ============================================================================
-- Section 4: Part 3 — Universal spectral cover integrality & openness
-- ============================================================================

private lemma specCoverHom_isIntegral (R : Type) [CommRing R] (n : ℕ) :
    (specCoverHom R n).IsIntegral := by
  let S := MvPolynomial (Fin n) R
  let Q := SpecCurveRing R n
  let mk : Polynomial S →+* Q := Ideal.Quotient.mk (Ideal.span ({univSpecPoly R n} : Set _))
  have hX_int : IsIntegral S (mk Polynomial.X) := by
    refine ⟨univSpecPoly R n, evalSpecPoly_monic _, ?_⟩
    have heval : ∀ p : Polynomial S,
        Polynomial.eval₂ (algebraMap S Q) (mk Polynomial.X) p = mk p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
      | monomial k c =>
        rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
    rw [heval]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact IsIntegral.add (R := S) (A := Q) hp hq
  | monomial k c =>
    have hmon : mk (Polynomial.monomial k c) =
        specCoverHom R n c * (mk Polynomial.X) ^ k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rfl
    rw [hmon]
    exact IsIntegral.mul (R := MvPolynomial (Fin n) R) (A := SpecCurveRing R n)
      (isIntegral_algebraMap (R := MvPolynomial (Fin n) R) (A := SpecCurveRing R n))
      (hX_int.pow k)

-- ============================================================================
-- Section 5: Part 4 — Local Jacobian criterion for cyclic covers
-- ============================================================================

private lemma cyclic_cover_smooth (k : Type) [Field k] (n : ℕ) (hnchar : (n : k) ≠ 0)
    (s₀ : Polynomial k)
    (hsimple : ∀ z₀ : k, s₀.eval z₀ = 0 → (Polynomial.derivative s₀).eval z₀ ≠ 0)
    (z₀ x₀ : k) :
    isSmoothAt (fun i : Fin n => if i.1 = 0 then s₀ else 0) z₀ x₀ := by
  have hn0 : 0 < n := by
    by_contra h
    have h0 : n = 0 := by omega
    subst h0
    simp at hnchar
  have hpoly : evalSpecPoly (fun i : Fin n => (if i.1 = 0 then s₀ else 0).eval z₀) =
      Polynomial.X ^ n + Polynomial.C (s₀.eval z₀) := by
    rw [evalSpecPoly]
    congr 1
    rw [Finset.sum_eq_single ⟨0, hn0⟩]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro hvanish
  rw [hpoly] at hvanish ⊢
  by_cases hx0 : x₀ = 0
  · right
    rw [hx0, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      zero_pow (ne_of_gt hn0), zero_add] at hvanish
    have hsum : ∑ i : Fin n,
        (Polynomial.derivative (if i.1 = 0 then s₀ else 0)).eval z₀ * (0 : k) ^ i.1 =
        (Polynomial.derivative s₀).eval z₀ := by
      rw [Finset.sum_eq_single ⟨0, hn0⟩]
      · simp
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hx0, hsum]
    exact hsimple z₀ hvanish
  · left
    simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero hnchar (pow_ne_zero _ hx0)

-- ============================================================================
-- Section 6: Part 5 — Refutation of pointwise irreducibility
-- ============================================================================

private lemma not_irreducible_of_monic_algClosed {k : Type} [Field k] [IsAlgClosed k]
    (p : Polynomial k) (hm : p.Monic) (hd : 2 ≤ p.natDegree) :
    ¬ Irreducible p := by
  have hdeg : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero]
    exact_mod_cast (by omega : p.natDegree ≠ 0)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
  have hdvd : Polynomial.X - Polynomial.C r ∣ p := Polynomial.dvd_iff_isRoot.mpr hr
  obtain ⟨q, hq⟩ := hdvd
  intro hirr
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have hdeg1 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg1
    omega
  · have hdegq := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hq0 : q ≠ 0 := hu.ne_zero
    have hprod : p.natDegree = (Polynomial.X - Polynomial.C r).natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0]
    rw [Polynomial.natDegree_X_sub_C, hdegq] at hprod
    omega

private lemma irreducible_X_pow_sub_C_X {k : Type} [Field k] {n : ℕ} (_hn : 2 ≤ n) :
    Irreducible ((Polynomial.X : Polynomial (Polynomial k)) ^ n -
      Polynomial.C (Polynomial.X : Polynomial k)) := by
  -- Swap the two polynomial variables: X ↦ C X, C X ↦ X
  let swapHom : Polynomial (Polynomial k) →+* Polynomial (Polynomial k) :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
      (Polynomial.C Polynomial.X)
  have hswap_invol : swapHom.comp swapHom = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext r; simp [swapHom]
      · simp [swapHom]
    · simp [swapHom]
  let swapEquiv : Polynomial (Polynomial k) ≃+* Polynomial (Polynomial k) :=
    { toFun := swapHom
      invFun := swapHom
      left_inv := fun p => congrFun (congrArg DFunLike.coe hswap_invol) p
      right_inv := fun p => congrFun (congrArg DFunLike.coe hswap_invol) p
      map_mul' := swapHom.map_mul
      map_add' := swapHom.map_add }
  have hswap_poly : swapEquiv ((Polynomial.X : Polynomial (Polynomial k)) ^ n -
      Polynomial.C (Polynomial.X : Polynomial k)) =
      -(Polynomial.X - Polynomial.C ((Polynomial.X : Polynomial k) ^ n)) := by
    change swapHom _ = _
    simp [swapHom]
  have hirr_lin : Irreducible (Polynomial.X - Polynomial.C ((Polynomial.X : Polynomial k) ^ n)) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := fun h => by
        rw [h, zero_mul] at hab
        exact Polynomial.X_sub_C_ne_zero _ hab
      have hb0 : b ≠ 0 := fun h => by
        rw [h, mul_zero] at hab
        exact Polynomial.X_sub_C_ne_zero _ hab
      have hdeg : (Polynomial.X - Polynomial.C ((Polynomial.X : Polynomial k) ^ n)).natDegree =
          a.natDegree + b.natDegree := by
        rw [hab, Polynomial.natDegree_mul ha0 hb0]
      rw [Polynomial.natDegree_X_sub_C] at hdeg
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hab
        rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C _).leadingCoeff] at this
        exact this.symm
      by_cases ha : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
        have hu : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
        have hlc_eq : a.coeff 0 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, ha]
        rw [hlc_eq]
        exact hu.map Polynomial.C
      · right
        have hb : b.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have hu : IsUnit b.leadingCoeff :=
          isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by rwa [mul_comm]⟩
        have hlc_eq : b.coeff 0 = b.leadingCoeff := by rw [Polynomial.leadingCoeff, hb]
        rw [hlc_eq]
        exact hu.map Polynomial.C
  have hirr_neg : Irreducible (-(Polynomial.X - Polynomial.C ((Polynomial.X : Polynomial k) ^ n))) :=
    Associated.irreducible ⟨-1, by simp⟩ hirr_lin
  rw [← hswap_poly] at hirr_neg
  exact (MulEquiv.irreducible_iff swapEquiv.toMulEquiv).mp hirr_neg

end

end OMA.S_mo_375948

open OMA.S_mo_375948

theorem OMA.solution : type_of% @OMA.S_mo_375948.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a b
    have hint := factorRingHom_isIntegral R a b
    exact ⟨hint, PrimeSpectrum.isClosedMap_comap_of_isIntegral _ hint⟩
  · intro R _ n
    have hopen := isOpen_reducibleLocus_compl R n
    exact ⟨hopen, fun B _ ψ => hopen.preimage (PrimeSpectrum.continuous_comap ψ)⟩
  · exact fun R K _ _ n φ f g hf hg hfa hgb hfg =>
      comap_mem_reducibleLocus R K n φ f g hf hg hfa hgb hfg
  · intro R _ n x hx
    rw [reducibleLocus, Set.mem_iUnion] at hx
    obtain ⟨a, y, hy⟩ := hx
    refine ⟨a.1, n - a.1, Nat.add_sub_of_le (Nat.le_of_lt a.2.2), y, a.2.1, by omega, hy,
      map_univSpecPoly_factorRingHomEq R _⟩
  · intro R _ n
    have hint := specCoverHom_isIntegral R n
    have hclosed := PrimeSpectrum.isClosedMap_comap_of_isIntegral (R := MvPolynomial (Fin n) R)
      (S := SpecCurveRing R n) (specCoverHom R n) hint
    refine ⟨hint, hclosed, fun I => ?_, ?_⟩
    · rw [isOpen_compl_iff]
      exact hclosed _ (PrimeSpectrum.isClosed_zeroLocus _)
    · rw [isOpen_compl_iff]
      exact hclosed _ (PrimeSpectrum.isClosed_zeroLocus _)
  · intro k _ n s z₀ x₀ h h0
    exact Or.inl (h h0)
  · exact fun k _ n hnchar s₀ hsimple z₀ x₀ => cyclic_cover_smooth k n hnchar s₀ hsimple z₀ x₀
  · intro k _ _ n hn
    refine ⟨fun s => not_irreducible_of_monic_algClosed _ (evalSpecPoly_monic s)
        (by rw [evalSpecPoly_natDegree]; exact hn),
      irreducible_X_pow_sub_C_X hn,
      fun z₀ => ?_⟩
    have hm : ((Polynomial.X : Polynomial k) ^ n - Polynomial.C z₀).Monic := by
      rw [sub_eq_add_neg]
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow n)
      rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by omega : 0 < n))
    have hd : ((Polynomial.X : Polynomial k) ^ n - Polynomial.C z₀).natDegree = n := by
      have hlt : (Polynomial.C z₀ : Polynomial k).degree < ((Polynomial.X : Polynomial k) ^ n).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by omega : 0 < n))
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg]),
        Polynomial.natDegree_X_pow]
    exact not_irreducible_of_monic_algClosed _ hm (by omega)
