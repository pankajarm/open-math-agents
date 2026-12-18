import OMAStatements.S_mo_378031

open OMA.S_mo_378031

-- Helper: monomial of degree 0 or ≥ 2 is in pinchedSubring k
private lemma monomial_mem_pinched {k : Type} [Field k] (d : Fin 2 →₀ ℕ) (c : k)
    (hd : d 0 + d 1 = 0 ∨ 2 ≤ d 0 + d 1) :
    MvPolynomial.monomial d c ∈ pinchedSubring k := by
  constructor
  · rw [MvPolynomial.coeff_monomial]
    have hne : d ≠ expX := by
      intro h
      have h0 : d 0 = 1 := by rw [h]; simp [expX]
      have h1 : d 1 = 0 := by rw [h]; simp [expX]
      omega
    simp [hne]
  · rw [MvPolynomial.coeff_monomial]
    have hne : d ≠ expY := by
      intro h
      have h0 : d 0 = 0 := by rw [h]; simp [expY]
      have h1 : d 1 = 1 := by rw [h]; simp [expY]
      omega
    simp [hne]

private noncomputable def xCube (k : Type) [Field k] : pinchedSubring k :=
  ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3, by
    have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3 =
        MvPolynomial.monomial (Finsupp.single 0 3) (1 : k) := by
      rw [pow_succ, sq, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        one_mul, one_mul, ← Finsupp.single_add, ← Finsupp.single_add]
    rw [hpow]
    exact monomial_mem_pinched _ _ (Or.inr (by simp))⟩

private noncomputable def yCube (k : Type) [Field k] : pinchedSubring k :=
  ⟨(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 3, by
    have hpow : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 3 =
        MvPolynomial.monomial (Finsupp.single 1 3) (1 : k) := by
      rw [pow_succ, sq, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        one_mul, one_mul, ← Finsupp.single_add, ← Finsupp.single_add]
    rw [hpow]
    exact monomial_mem_pinched _ _ (Or.inr (by simp))⟩

private noncomputable def xyProd (k : Type) [Field k] : pinchedSubring k :=
  ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) k), by
    have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
        MvPolynomial.monomial (expX + expY) (1 : k) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]; rfl
    rw [hpow]
    exact monomial_mem_pinched _ _ (Or.inr (by simp [expX, expY]))⟩

private noncomputable def pinchedC (k : Type) [Field k] : k →+* pinchedSubring k where
  toFun c := ⟨MvPolynomial.C c, by
    rw [MvPolynomial.C_apply]; exact monomial_mem_pinched 0 c (Or.inl (by simp))⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)

-- Part 2b: ¬ IsIntegrallyClosed (pinchedSubring k)
set_option maxHeartbeats 800000 in
private lemma not_isIntegrallyClosed_pinched (k : Type) [Field k] :
    ¬ IsIntegrallyClosed (pinchedSubring k) := by
  intro hIC
  have hx2_ne : xSq k ≠ 0 := by
    intro h
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 = 0 := congrArg Subtype.val h
    have h2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) = 0 := eq_zero_of_pow_eq_zero h1
    have h3 := congrArg (MvPolynomial.coeff expX) h2
    simp [expX, MvPolynomial.coeff_X] at h3
  have hx2_neK : algebraMap (pinchedSubring k) (FractionRing (pinchedSubring k)) (xSq k) ≠ 0 := by
    intro h
    exact hx2_ne (IsFractionRing.injective (pinchedSubring k) (FractionRing (pinchedSubring k)) (by simpa using h))
  let α : FractionRing (pinchedSubring k) :=
    algebraMap (pinchedSubring k) (FractionRing (pinchedSubring k)) (xCube k) /
      algebraMap (pinchedSubring k) (FractionRing (pinchedSubring k)) (xSq k)
  have hα_sq : α ^ 2 = algebraMap (pinchedSubring k) (FractionRing (pinchedSubring k)) (xSq k) := by
    change (algebraMap (pinchedSubring k) (FractionRing (pinchedSubring k)) (xCube k) /
      algebraMap (pinchedSubring k) (FractionRing (pinchedSubring k)) (xSq k)) ^ 2 = _
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hx2_neK), ← map_pow, ← map_pow, ← map_mul]
    congr 1
    apply Subtype.ext
    change ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3) ^ 2 =
      (MvPolynomial.X 0) ^ 2 * ((MvPolynomial.X 0) ^ 2) ^ 2
    ring
  have hint : IsIntegral (pinchedSubring k) α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (xSq k), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C (xSq k) (by decide)
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        hα_sq]
  obtain ⟨r, hr⟩ := hIC.algebraMap_eq_of_integral hint
  have hmulK : algebraMap (pinchedSubring k) (FractionRing (pinchedSubring k)) (r * xSq k) =
      algebraMap (pinchedSubring k) (FractionRing (pinchedSubring k)) (xCube k) := by
    rw [map_mul, hr]
    exact div_mul_cancel₀ _ hx2_neK
  have hmul : r * xSq k = xCube k :=
    IsFractionRing.injective (pinchedSubring k) (FractionRing (pinchedSubring k)) hmulK
  have hval : (r : MvPolynomial (Fin 2) k) * (MvPolynomial.X 0) ^ 2 = (MvPolynomial.X 0) ^ 3 :=
    congrArg Subtype.val hmul
  have hX0_ne : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 ≠ 0 := by
    intro h
    have h2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) = 0 := eq_zero_of_pow_eq_zero h
    have h3 := congrArg (MvPolynomial.coeff expX) h2
    simp [expX, MvPolynomial.coeff_X] at h3
  have hr_eq : (r : MvPolynomial (Fin 2) k) = MvPolynomial.X 0 := by
    apply mul_right_cancel₀ hX0_ne
    rw [hval]; ring
  have hcoeff := r.2.1
  rw [hr_eq] at hcoeff
  simp [expX, MvPolynomial.coeff_X] at hcoeff

-- Part 3a: ker(evalOrigin k) is maximal
private lemma ker_evalOrigin_isMaximal (k : Type) [Field k] :
    (RingHom.ker (evalOrigin k)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  refine ⟨⟨MvPolynomial.C c, ?_⟩, ?_⟩
  · rw [MvPolynomial.C_apply]
    exact monomial_mem_pinched 0 c (Or.inl (by simp))
  · simp [evalOrigin]

-- Part 3b: (X i) is prime in MvPolynomial (Fin 2) k
private lemma span_X_isPrime (k : Type) [Field k] (i : Fin 2) :
    (Ideal.span ({MvPolynomial.X i} : Set (MvPolynomial (Fin 2) k))).IsPrime := by
  let ev : MvPolynomial (Fin 2) k →+* Polynomial k :=
    (MvPolynomial.aeval (fun j : Fin 2 => if j = i then (0 : Polynomial k) else Polynomial.X)).toRingHom
  have hker : Ideal.span ({MvPolynomial.X i} : Set (MvPolynomial (Fin 2) k)) = RingHom.ker ev := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change ev (MvPolynomial.X i) = 0
      simp [ev]
    · intro p hp
      rw [RingHom.mem_ker] at hp
      rw [MvPolynomial.as_sum p]
      apply Submodule.sum_mem
      intro d hd
      by_cases hdi : d i = 0
      · exfalso
        have hcoeff_ne : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have hev_p : Polynomial.coeff (ev p) (d (1 - i)) = MvPolynomial.coeff d p := by
          rw [MvPolynomial.as_sum p, map_sum, Polynomial.finset_sum_coeff]
          rw [Finset.sum_eq_single d]
          · simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Algebra.smul_def,
              Polynomial.algebraMap_eq]
            fin_cases i
            · dsimp only at hdi ⊢
              rw [if_pos (by decide), if_neg (by decide), show d 0 = 0 from hdi, pow_zero, one_mul,
                Polynomial.coeff_C_mul_X_pow, if_pos (congrArg d (by decide)), ← MvPolynomial.as_sum p]
            · dsimp only at hdi ⊢
              rw [if_neg (by decide), if_pos (by decide), show d 1 = 0 from hdi, pow_zero, mul_one,
                Polynomial.coeff_C_mul_X_pow, if_pos (congrArg d (by decide)), ← MvPolynomial.as_sum p]
          · intro d' _ hne
            simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
              Polynomial.algebraMap_eq]
            by_cases hd'i : d' i = 0
            · have hne1 : d' (1 - i) ≠ d (1 - i) := by
                intro heq; apply hne; ext j; fin_cases i <;> fin_cases j <;> simp_all
              fin_cases i
              · dsimp only at hd'i hne1 ⊢
                rw [if_pos (by decide), if_neg (by decide), show d' 0 = 0 from hd'i, pow_zero, one_mul,
                  Polynomial.coeff_C_mul_X_pow, if_neg (by simpa using hne1.symm)]
              · dsimp only at hd'i hne1 ⊢
                rw [if_neg (by decide), if_pos (by decide), show d' 1 = 0 from hd'i, pow_zero, mul_one,
                  Polynomial.coeff_C_mul_X_pow, if_neg (by simpa using hne1.symm)]
            · fin_cases i
              · dsimp only
                rw [if_pos (by decide), zero_pow (by simpa using hd'i), zero_mul, mul_zero, Polynomial.coeff_zero]
              · dsimp only
                rw [if_neg (by decide), if_pos (by decide), zero_pow (by simpa using hd'i), mul_zero, mul_zero, Polynomial.coeff_zero]
          · intro hnot; exact absurd hd hnot
        rw [hp, Polynomial.coeff_zero] at hev_p
        exact hcoeff_ne hev_p.symm
      · let d' : Fin 2 →₀ ℕ := d - Finsupp.single i 1
        have hd' : d' + Finsupp.single i 1 = d := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [d']; omega
          · simp [d', Finsupp.single_apply, Ne.symm hj]
        have hmul : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            MvPolynomial.monomial d' (MvPolynomial.coeff d p) * MvPolynomial.X i := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hd']
        rw [hmul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  rw [hker]
  exact RingHom.ker_isPrime ev

-- Part 3c & 4a: for r with evalOrigin k r = 0
private lemma mem_ker_evalOrigin_props (k : Type) [Field k] (r : pinchedSubring k)
    (hr : evalOrigin k r = 0) :
    blowupChart1 k r ∈ Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) k)) ∧
    blowupChart2 k r ∈ Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k)) ∧
    r ^ 2 ∈ Ideal.span ({xSq k, ySq k} : Set (pinchedSubring k)) := by
  have hsupp : ∀ d ∈ (r : MvPolynomial (Fin 2) k).support, 2 ≤ d 0 + d 1 := by
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd
    by_contra hlt
    have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hd0 : d = 0 := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hd0] at hd
      have hc0 : MvPolynomial.coeff 0 (r : MvPolynomial (Fin 2) k) = 0 := by
        simpa [evalOrigin, MvPolynomial.constantCoeff_eq] using hr
      exact hd hc0
    · have hdx : d = expX := by ext i; fin_cases i <;> simp [expX, h0, h1]
      rw [hdx] at hd
      exact hd r.2.1
    · have hdy : d = expY := by ext i; fin_cases i <;> simp [expY, h0, h1]
      rw [hdy] at hd
      exact hd r.2.2
  refine ⟨?_, ?_, ?_⟩
  · -- blowupChart1 k r ∈ Ideal.span {X 0}
    rw [blowupChart1, RingHom.comp_apply, Subring.coe_subtype, MvPolynomial.as_sum (r : MvPolynomial (Fin 2) k),
      map_sum]
    apply Submodule.sum_mem
    intro d hd
    have hdeg := hsupp d hd
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, MvPolynomial.algebraMap_eq]
    have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ d 0 *
        ((MvPolynomial.X 0) ^ d 1 * (MvPolynomial.X 1) ^ d 1) =
        MvPolynomial.X 0 * ((MvPolynomial.X 0) ^ (d 0 + d 1 - 1) * (MvPolynomial.X 1) ^ d 1) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_succ']
      congr 2; omega
    rw [hpow, ← mul_assoc, mul_comm (MvPolynomial.C _), mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · -- blowupChart2 k r ∈ Ideal.span {X 1}
    rw [blowupChart2, RingHom.comp_apply, Subring.coe_subtype, MvPolynomial.as_sum (r : MvPolynomial (Fin 2) k),
      map_sum]
    apply Submodule.sum_mem
    intro d hd
    have hdeg := hsupp d hd
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, MvPolynomial.algebraMap_eq]
    have hpow : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ d 0 * (MvPolynomial.X 1) ^ d 0) *
        (MvPolynomial.X 1) ^ d 1 =
        MvPolynomial.X 1 * ((MvPolynomial.X 0) ^ d 0 * (MvPolynomial.X 1) ^ (d 0 + d 1 - 1)) := by
      have : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ d 0 * (MvPolynomial.X 1) ^ d 1 =
          MvPolynomial.X 1 * (MvPolynomial.X 1) ^ (d 0 + d 1 - 1) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      rw [mul_assoc, this]; ring
    rw [hpow, ← mul_assoc, mul_comm (MvPolynomial.C _), mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · -- r ^ 2 ∈ Ideal.span {xSq k, ySq k}
    have hsupp2 : ∀ e ∈ ((r ^ 2 : pinchedSubring k) : MvPolynomial (Fin 2) k).support, 4 ≤ e 0 + e 1 := by
      intro e he
      rw [Subring.coe_pow, sq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
      obtain ⟨⟨d1, d2⟩, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [Finset.mem_antidiagonal] at hd
      have h1 : d1 ∈ (r : MvPolynomial (Fin 2) k).support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have h2 : d2 ∈ (r : MvPolynomial (Fin 2) k).support :=
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hd1 := hsupp d1 h1
      have hd2 := hsupp d2 h2
      have he0 : d1 0 + d2 0 = e 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hd
      have he1 : d1 1 + d2 1 = e 1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hd
      omega
    have hsum_eq : r ^ 2 = ∑ e ∈ ((r ^ 2 : pinchedSubring k) : MvPolynomial (Fin 2) k).support.attach,
        (⟨MvPolynomial.monomial e.1 (MvPolynomial.coeff e.1 ((r ^ 2 : pinchedSubring k) : MvPolynomial (Fin 2) k)),
          monomial_mem_pinched e.1 _ (Or.inr (by have := hsupp2 e.1 e.2; omega))⟩ : pinchedSubring k) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      conv_lhs => rw [MvPolynomial.as_sum ((r ^ 2 : pinchedSubring k) : MvPolynomial (Fin 2) k)]
      exact (Finset.sum_attach _ _).symm
    rw [hsum_eq]
    apply Submodule.sum_mem
    intro e _
    have he4 := hsupp2 e.1 e.2
    by_cases h0 : 2 ≤ e.1 0
    · let d' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e.1 0 - 2, e.1 1]
      have hd' : d' + Finsupp.single 0 2 = e.1 := by
        ext i; fin_cases i <;> simp [d'] <;> omega
      have hdeg' : 2 ≤ d' 0 + d' 1 := by simp [d']; omega
      let q : pinchedSubring k := ⟨MvPolynomial.monomial d' (MvPolynomial.coeff e.1 ((r ^ 2 : pinchedSubring k) : MvPolynomial (Fin 2) k)),
        monomial_mem_pinched d' _ (Or.inr hdeg')⟩
      have hmul : (⟨MvPolynomial.monomial e.1 (MvPolynomial.coeff e.1 ((r ^ 2 : pinchedSubring k) : MvPolynomial (Fin 2) k)),
          monomial_mem_pinched e.1 _ (Or.inr (by omega))⟩ : pinchedSubring k) = q * xSq k := by
        apply Subtype.ext
        change MvPolynomial.monomial e.1 _ = MvPolynomial.monomial d' _ * (MvPolynomial.X 0) ^ 2
        have hx2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
          rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
        rw [hx2, MvPolynomial.monomial_mul, mul_one, hd']
      rw [hmul]
      exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert _ _))
    · have h1 : 2 ≤ e.1 1 := by omega
      let d' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e.1 0, e.1 1 - 2]
      have hd' : d' + Finsupp.single 1 2 = e.1 := by
        ext i; fin_cases i <;> simp [d'] <;> omega
      have hdeg' : 2 ≤ d' 0 + d' 1 := by simp [d']; omega
      let q : pinchedSubring k := ⟨MvPolynomial.monomial d' (MvPolynomial.coeff e.1 ((r ^ 2 : pinchedSubring k) : MvPolynomial (Fin 2) k)),
        monomial_mem_pinched d' _ (Or.inr hdeg')⟩
      have hmul : (⟨MvPolynomial.monomial e.1 (MvPolynomial.coeff e.1 ((r ^ 2 : pinchedSubring k) : MvPolynomial (Fin 2) k)),
          monomial_mem_pinched e.1 _ (Or.inr (by omega))⟩ : pinchedSubring k) = q * ySq k := by
        apply Subtype.ext
        change MvPolynomial.monomial e.1 _ = MvPolynomial.monomial d' _ * (MvPolynomial.X 1) ^ 2
        have hy2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
          rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
        rw [hy2, MvPolynomial.monomial_mul, mul_one, hd']
      rw [hmul]
      exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

-- Part 4b: Localization isomorphisms
private lemma loc_iso_1 (k : Type) [Field k] :
    ∃ e1 : Localization.Away (xSq k) ≃+* Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k),
      ∀ r : pinchedSubring k,
        e1 (algebraMap (pinchedSubring k) (Localization.Away (xSq k)) r) =
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k))
            (blowupChart1 k r) := by
  let R := pinchedSubring k
  let S := MvPolynomial (Fin 2) k
  let LR := Localization.Away (xSq k)
  let LS := Localization.Away (MvPolynomial.X 0 : S)
  let iR : R →+* LR := algebraMap R LR
  let iS : S →+* LS := algebraMap S LS
  have hunit1 : IsUnit ((iS.comp (blowupChart1 k)) (xSq k)) := by
    have h1 : blowupChart1 k (xSq k) = (MvPolynomial.X 0 : S) ^ 2 := by
      simp [blowupChart1, xSq]
    rw [RingHom.comp_apply, h1, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0 : S)).pow 2
  let φ : LR →+* LS := IsLocalization.Away.lift (xSq k) (g := iS.comp (blowupChart1 k)) hunit1
  have hφ : ∀ r : R, φ (iR r) = iS (blowupChart1 k r) := fun r =>
    IsLocalization.Away.lift_eq (xSq k) hunit1 r
  let invX2 : LR := IsLocalization.Away.invSelf (xSq k)
  have hinvX2 : iR (xSq k) * invX2 = 1 := by
    exact IsLocalization.Away.mul_invSelf (xSq k)
  let uImg : LR := iR (xCube k) * invX2
  let vImg : LR := iR (xyProd k) * invX2
  let g : S →+* LR := MvPolynomial.eval₂Hom (iR.comp (pinchedC k)) (![uImg, vImg] : Fin 2 → LR)
  have huImg_sq : uImg ^ 2 = iR (xSq k) := by
    dsimp only [uImg]
    rw [mul_pow, ← map_pow]
    have h1 : (xCube k) ^ 2 = (xSq k) ^ 3 := by
      apply Subtype.ext
      change ((MvPolynomial.X 0 : S) ^ 3) ^ 2 = ((MvPolynomial.X 0 : S) ^ 2) ^ 3
      ring
    rw [h1, map_pow]
    calc iR (xSq k) ^ 3 * invX2 ^ 2
        = iR (xSq k) * (iR (xSq k) * invX2) ^ 2 := by ring
      _ = iR (xSq k) := by rw [hinvX2, one_pow, mul_one]
  have hunit2 : IsUnit (g (MvPolynomial.X 0 : S)) := by
    have hg0 : g (MvPolynomial.X 0 : S) = uImg := by
      dsimp only [g]; rw [MvPolynomial.eval₂Hom_X']; rfl
    rw [hg0]
    refine IsUnit.of_mul_eq_one (uImg * invX2) ?_
    rw [← mul_assoc, ← sq, huImg_sq, hinvX2]
  let ψ : LS →+* LR := IsLocalization.Away.lift (MvPolynomial.X 0 : S) (g := g) hunit2
  have hψ : ∀ p : S, ψ (iS p) = g p := fun p =>
    IsLocalization.Away.lift_eq (MvPolynomial.X 0 : S) hunit2 p
  have hg_chart : ∀ r : R, g (blowupChart1 k r) = iR r := by
    let j : S →+* LR := g.comp (MvPolynomial.aeval
      (![(MvPolynomial.X 0 : S), (MvPolynomial.X 0 : S) * (MvPolynomial.X 1 : S)] : Fin 2 → S)).toRingHom
    have hx2_mul_mem : ∀ p : S, (MvPolynomial.X 0 : S) ^ 2 * p ∈ pinchedSubring k := by
      intro p
      rw [MvPolynomial.as_sum p, Finset.mul_sum]
      apply Subring.sum_mem
      intro d _
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add,
        MvPolynomial.monomial_mul, one_mul]
      exact monomial_mem_pinched _ _ (Or.inr (by simp; omega))
    have hx2_y_mem : (MvPolynomial.X 0 : S) ^ 2 * (MvPolynomial.X 1 : S) ∈ pinchedSubring k :=
      hx2_mul_mem (MvPolynomial.X 1)
    have h_on_S : ∀ p : S, iR ⟨(MvPolynomial.X 0 : S) ^ 2 * p, hx2_mul_mem p⟩ = iR (xSq k) * j p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hC : (⟨(MvPolynomial.X 0 : S) ^ 2 * MvPolynomial.C c, hx2_mul_mem _⟩ : R) =
            xSq k * ⟨MvPolynomial.C c, by
              rw [MvPolynomial.C_apply]; exact monomial_mem_pinched 0 c (Or.inl (by simp))⟩ := by
          apply Subtype.ext; rfl
        rw [hC, map_mul]
        congr 1
        have : j (MvPolynomial.C c) = iR ⟨MvPolynomial.C c, by
            rw [MvPolynomial.C_apply]; exact monomial_mem_pinched 0 c (Or.inl (by simp))⟩ := by
          dsimp only [j, g]
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]
          rfl
        exact this.symm
      | add p q ihp ihq =>
        have hadd : (⟨(MvPolynomial.X 0 : S) ^ 2 * (p + q), hx2_mul_mem _⟩ : R) =
            ⟨(MvPolynomial.X 0 : S) ^ 2 * p, hx2_mul_mem p⟩ +
            ⟨(MvPolynomial.X 0 : S) ^ 2 * q, hx2_mul_mem q⟩ := by
          apply Subtype.ext; change _ = _ + _; ring
        rw [hadd, map_add, ihp, ihq, map_add, mul_add]
      | mul_X p idx ih =>
        rw [map_mul, ← mul_assoc (iR _), ← ih]
        fin_cases idx
        · change iR ⟨(MvPolynomial.X 0 : S) ^ 2 * (p * MvPolynomial.X 0), _⟩ =
            iR ⟨(MvPolynomial.X 0 : S) ^ 2 * p, _⟩ * j (MvPolynomial.X 0)
          have hj0 : j (MvPolynomial.X 0 : S) = uImg := by
            dsimp only [j, g]
            rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
            simp only [Matrix.cons_val_zero]
            rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [hj0]
          dsimp only [uImg]
          have h1 : (⟨(MvPolynomial.X 0 : S) ^ 2 * (p * MvPolynomial.X 0), hx2_mul_mem _⟩ : R) * xSq k =
              ⟨(MvPolynomial.X 0 : S) ^ 2 * p, hx2_mul_mem p⟩ * xCube k := by
            apply Subtype.ext; simp [xSq, xCube, xyProd, ySq, yCube]; ring
          calc iR ⟨(MvPolynomial.X 0 : S) ^ 2 * (p * MvPolynomial.X 0), hx2_mul_mem _⟩
              = iR ⟨(MvPolynomial.X 0 : S) ^ 2 * (p * MvPolynomial.X 0), hx2_mul_mem _⟩ * (iR (xSq k) * invX2) := by
                  rw [hinvX2, mul_one]
            _ = iR (⟨(MvPolynomial.X 0 : S) ^ 2 * (p * MvPolynomial.X 0), hx2_mul_mem _⟩ * xSq k) * invX2 := by
                  rw [map_mul, mul_assoc]
            _ = iR (⟨(MvPolynomial.X 0 : S) ^ 2 * p, hx2_mul_mem p⟩ * xCube k) * invX2 := by rw [h1]
            _ = iR ⟨(MvPolynomial.X 0 : S) ^ 2 * p, hx2_mul_mem p⟩ * (iR (xCube k) * invX2) := by
                  rw [map_mul, mul_assoc]
        · change iR ⟨(MvPolynomial.X 0 : S) ^ 2 * (p * MvPolynomial.X 1), _⟩ =
            iR ⟨(MvPolynomial.X 0 : S) ^ 2 * p, _⟩ * j (MvPolynomial.X 1)
          have hj1 : j (MvPolynomial.X 1 : S) = uImg * vImg := by
            dsimp only [j, g]
            rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_mul]
            rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; rfl
          rw [hj1]
          dsimp only [uImg, vImg]
          have h1 : (⟨(MvPolynomial.X 0 : S) ^ 2 * (p * MvPolynomial.X 1), hx2_mul_mem _⟩ : R) * (xSq k) ^ 2 =
              ⟨(MvPolynomial.X 0 : S) ^ 2 * p, hx2_mul_mem p⟩ * xCube k * xyProd k := by
            apply Subtype.ext; simp [xSq, xCube, xyProd, ySq, yCube]; ring
          calc iR ⟨(MvPolynomial.X 0 : S) ^ 2 * (p * MvPolynomial.X 1), hx2_mul_mem _⟩
              = iR ⟨(MvPolynomial.X 0 : S) ^ 2 * (p * MvPolynomial.X 1), hx2_mul_mem _⟩ * (iR (xSq k) * invX2) ^ 2 := by
                  rw [hinvX2, one_pow, mul_one]
            _ = iR (⟨(MvPolynomial.X 0 : S) ^ 2 * (p * MvPolynomial.X 1), hx2_mul_mem _⟩ * (xSq k) ^ 2) * invX2 ^ 2 := by
                  rw [map_mul, map_pow]; ring
            _ = iR (⟨(MvPolynomial.X 0 : S) ^ 2 * p, hx2_mul_mem p⟩ * xCube k * xyProd k) * invX2 ^ 2 := by rw [h1]
            _ = iR ⟨(MvPolynomial.X 0 : S) ^ 2 * p, hx2_mul_mem p⟩ * (iR (xCube k) * invX2 * (iR (xyProd k) * invX2)) := by
                  rw [map_mul, map_mul]; ring
    intro r
    have hmul : iR (xSq k) * g (blowupChart1 k r) = iR (xSq k) * iR r := by
      have h1 : iR (xSq k) * j (r : S) = iR ⟨(MvPolynomial.X 0 : S) ^ 2 * (r : S), hx2_mul_mem r.1⟩ :=
        (h_on_S r.1).symm
      have h2 : (⟨(MvPolynomial.X 0 : S) ^ 2 * (r : S), hx2_mul_mem r.1⟩ : R) = xSq k * r := by
        apply Subtype.ext; rfl
      rw [h2, map_mul] at h1
      exact h1
    calc g (blowupChart1 k r)
        = (iR (xSq k) * invX2) * g (blowupChart1 k r) := by rw [hinvX2, one_mul]
      _ = invX2 * (iR (xSq k) * g (blowupChart1 k r)) := by ring
      _ = invX2 * (iR (xSq k) * iR r) := by rw [hmul]
      _ = (iR (xSq k) * invX2) * iR r := by ring
      _ = iR r := by rw [hinvX2, one_mul]
  have hψφ : ψ.comp φ = RingHom.id LR := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (xSq k))
    ext r
    change ψ (φ (iR r)) = iR r
    rw [hφ, hψ, hg_chart]
  have hφψ : φ.comp ψ = RingHom.id LS := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 0 : S))
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (ψ (iS (MvPolynomial.C c))) = iS (MvPolynomial.C c)
      rw [hψ]
      dsimp only [g]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hφ]
      congr 1
      simp [blowupChart1, pinchedC]
    · intro j
      change φ (ψ (iS (MvPolynomial.X j))) = iS (MvPolynomial.X j)
      rw [hψ]
      fin_cases j
      · have hg0 : g (MvPolynomial.X 0 : S) = uImg := by
          dsimp only [g]; rw [MvPolynomial.eval₂Hom_X']; rfl
        change φ (g (MvPolynomial.X 0)) = iS (MvPolynomial.X 0)
        rw [hg0]
        dsimp only [uImg]
        rw [map_mul, hφ]
        have hinv_img : φ invX2 * iS ((MvPolynomial.X 0 : S) ^ 2) = 1 := by
          have h1 := congrArg φ hinvX2
          rw [map_mul, map_one, hφ] at h1
          have h2 : blowupChart1 k (xSq k) = (MvPolynomial.X 0 : S) ^ 2 := by
            simp [blowupChart1, xSq]
          rw [h2, mul_comm] at h1
          exact h1
        have h3 : blowupChart1 k (xCube k) = (MvPolynomial.X 0 : S) ^ 3 := by
          simp [blowupChart1, xCube]
        rw [h3]
        calc iS ((MvPolynomial.X 0 : S) ^ 3) * φ invX2
            = iS (MvPolynomial.X 0 : S) * (φ invX2 * iS ((MvPolynomial.X 0 : S) ^ 2)) := by
                rw [pow_succ, map_mul]; ring
          _ = iS (MvPolynomial.X 0 : S) := by rw [hinv_img, mul_one]
      · have hg1 : g (MvPolynomial.X 1 : S) = vImg := by
          dsimp only [g]; rw [MvPolynomial.eval₂Hom_X']; rfl
        change φ (g (MvPolynomial.X 1)) = iS (MvPolynomial.X 1)
        rw [hg1]
        dsimp only [vImg]
        rw [map_mul, hφ]
        have hinv_img : φ invX2 * iS ((MvPolynomial.X 0 : S) ^ 2) = 1 := by
          have h1 := congrArg φ hinvX2
          rw [map_mul, map_one, hφ] at h1
          have h2 : blowupChart1 k (xSq k) = (MvPolynomial.X 0 : S) ^ 2 := by
            simp [blowupChart1, xSq]
          rw [h2, mul_comm] at h1
          exact h1
        have h3 : blowupChart1 k (xyProd k) = (MvPolynomial.X 0 : S) ^ 2 * (MvPolynomial.X 1 : S) := by
          simp [blowupChart1, xyProd]; ring
        rw [h3]
        calc iS ((MvPolynomial.X 0 : S) ^ 2 * (MvPolynomial.X 1 : S)) * φ invX2
            = iS (MvPolynomial.X 1 : S) * (φ invX2 * iS ((MvPolynomial.X 0 : S) ^ 2)) := by
                rw [map_mul]; ring
          _ = iS (MvPolynomial.X 1 : S) := by rw [hinv_img, mul_one]
  exact ⟨RingEquiv.ofRingHom φ ψ hφψ hψφ, hφ⟩

private lemma loc_iso_2 (k : Type) [Field k] :
    ∃ e2 : Localization.Away (ySq k) ≃+* Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k),
      ∀ r : pinchedSubring k,
        e2 (algebraMap (pinchedSubring k) (Localization.Away (ySq k)) r) =
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k))
            (blowupChart2 k r) := by
  let R := pinchedSubring k
  let S := MvPolynomial (Fin 2) k
  let LR := Localization.Away (ySq k)
  let LS := Localization.Away (MvPolynomial.X 1 : S)
  let iR : R →+* LR := algebraMap R LR
  let iS : S →+* LS := algebraMap S LS
  have hunit1 : IsUnit ((iS.comp (blowupChart2 k)) (ySq k)) := by
    have h1 : blowupChart2 k (ySq k) = (MvPolynomial.X 1 : S) ^ 2 := by
      simp [blowupChart2, ySq]
    rw [RingHom.comp_apply, h1, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 1 : S)).pow 2
  let φ : LR →+* LS := IsLocalization.Away.lift (ySq k) (g := iS.comp (blowupChart2 k)) hunit1
  have hφ : ∀ r : R, φ (iR r) = iS (blowupChart2 k r) := fun r =>
    IsLocalization.Away.lift_eq (ySq k) hunit1 r
  let invY2 : LR := IsLocalization.Away.invSelf (ySq k)
  have hinvY2 : iR (ySq k) * invY2 = 1 := by
    exact IsLocalization.Away.mul_invSelf (ySq k)
  let sImg : LR := iR (xyProd k) * invY2
  let tImg : LR := iR (yCube k) * invY2
  let g : S →+* LR := MvPolynomial.eval₂Hom (iR.comp (pinchedC k)) (![sImg, tImg] : Fin 2 → LR)
  have htImg_sq : tImg ^ 2 = iR (ySq k) := by
    dsimp only [tImg]
    rw [mul_pow, ← map_pow]
    have h1 : (yCube k) ^ 2 = (ySq k) ^ 3 := by
      apply Subtype.ext
      change ((MvPolynomial.X 1 : S) ^ 3) ^ 2 = ((MvPolynomial.X 1 : S) ^ 2) ^ 3
      ring
    rw [h1, map_pow]
    calc iR (ySq k) ^ 3 * invY2 ^ 2
        = iR (ySq k) * (iR (ySq k) * invY2) ^ 2 := by ring
      _ = iR (ySq k) := by rw [hinvY2, one_pow, mul_one]
  have hunit2 : IsUnit (g (MvPolynomial.X 1 : S)) := by
    have hg1 : g (MvPolynomial.X 1 : S) = tImg := by
      dsimp only [g]; rw [MvPolynomial.eval₂Hom_X']; rfl
    rw [hg1]
    refine IsUnit.of_mul_eq_one (tImg * invY2) ?_
    rw [← mul_assoc, ← sq, htImg_sq, hinvY2]
  let ψ : LS →+* LR := IsLocalization.Away.lift (MvPolynomial.X 1 : S) (g := g) hunit2
  have hψ : ∀ p : S, ψ (iS p) = g p := fun p =>
    IsLocalization.Away.lift_eq (MvPolynomial.X 1 : S) hunit2 p
  have hg_chart : ∀ r : R, g (blowupChart2 k r) = iR r := by
    let j : S →+* LR := g.comp (MvPolynomial.aeval
      (![(MvPolynomial.X 0 : S) * (MvPolynomial.X 1 : S), (MvPolynomial.X 1 : S)] : Fin 2 → S)).toRingHom
    have hy2_mul_mem : ∀ p : S, (MvPolynomial.X 1 : S) ^ 2 * p ∈ pinchedSubring k := by
      intro p
      rw [MvPolynomial.as_sum p, Finset.mul_sum]
      apply Subring.sum_mem
      intro d _
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add,
        MvPolynomial.monomial_mul, one_mul]
      exact monomial_mem_pinched _ _ (Or.inr (by simp; omega))
    have h_on_S : ∀ p : S, iR ⟨(MvPolynomial.X 1 : S) ^ 2 * p, hy2_mul_mem p⟩ = iR (ySq k) * j p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hC : (⟨(MvPolynomial.X 1 : S) ^ 2 * MvPolynomial.C c, hy2_mul_mem _⟩ : R) =
            ySq k * ⟨MvPolynomial.C c, by
              rw [MvPolynomial.C_apply]; exact monomial_mem_pinched 0 c (Or.inl (by simp))⟩ := by
          apply Subtype.ext; rfl
        rw [hC, map_mul]
        congr 1
        have : j (MvPolynomial.C c) = iR ⟨MvPolynomial.C c, by
            rw [MvPolynomial.C_apply]; exact monomial_mem_pinched 0 c (Or.inl (by simp))⟩ := by
          dsimp only [j, g]
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]
          rfl
        exact this.symm
      | add p q ihp ihq =>
        have hadd : (⟨(MvPolynomial.X 1 : S) ^ 2 * (p + q), hy2_mul_mem _⟩ : R) =
            ⟨(MvPolynomial.X 1 : S) ^ 2 * p, hy2_mul_mem p⟩ +
            ⟨(MvPolynomial.X 1 : S) ^ 2 * q, hy2_mul_mem q⟩ := by
          apply Subtype.ext; change _ = _ + _; ring
        rw [hadd, map_add, ihp, ihq, map_add, mul_add]
      | mul_X p idx ih =>
        rw [map_mul, ← mul_assoc (iR _), ← ih]
        fin_cases idx
        · change iR ⟨(MvPolynomial.X 1 : S) ^ 2 * (p * MvPolynomial.X 0), _⟩ =
            iR ⟨(MvPolynomial.X 1 : S) ^ 2 * p, _⟩ * j (MvPolynomial.X 0)
          have hj0 : j (MvPolynomial.X 0 : S) = sImg * tImg := by
            dsimp only [j, g]
            rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
            simp only [Matrix.cons_val_zero, map_mul]
            rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; rfl
          rw [hj0]
          dsimp only [sImg, tImg]
          have h1 : (⟨(MvPolynomial.X 1 : S) ^ 2 * (p * MvPolynomial.X 0), hy2_mul_mem _⟩ : R) * (ySq k) ^ 2 =
              ⟨(MvPolynomial.X 1 : S) ^ 2 * p, hy2_mul_mem p⟩ * xyProd k * yCube k := by
            apply Subtype.ext; simp [xSq, xCube, xyProd, ySq, yCube]; ring
          calc iR ⟨(MvPolynomial.X 1 : S) ^ 2 * (p * MvPolynomial.X 0), hy2_mul_mem _⟩
              = iR ⟨(MvPolynomial.X 1 : S) ^ 2 * (p * MvPolynomial.X 0), hy2_mul_mem _⟩ * (iR (ySq k) * invY2) ^ 2 := by
                  rw [hinvY2, one_pow, mul_one]
            _ = iR (⟨(MvPolynomial.X 1 : S) ^ 2 * (p * MvPolynomial.X 0), hy2_mul_mem _⟩ * (ySq k) ^ 2) * invY2 ^ 2 := by
                  rw [map_mul, map_pow]; ring
            _ = iR (⟨(MvPolynomial.X 1 : S) ^ 2 * p, hy2_mul_mem p⟩ * xyProd k * yCube k) * invY2 ^ 2 := by rw [h1]
            _ = iR ⟨(MvPolynomial.X 1 : S) ^ 2 * p, hy2_mul_mem p⟩ * (iR (xyProd k) * invY2 * (iR (yCube k) * invY2)) := by
                  rw [map_mul, map_mul]; ring
        · change iR ⟨(MvPolynomial.X 1 : S) ^ 2 * (p * MvPolynomial.X 1), _⟩ =
            iR ⟨(MvPolynomial.X 1 : S) ^ 2 * p, _⟩ * j (MvPolynomial.X 1)
          have hj1 : j (MvPolynomial.X 1 : S) = tImg := by
            dsimp only [j, g]
            rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [hj1]
          dsimp only [tImg]
          have h1 : (⟨(MvPolynomial.X 1 : S) ^ 2 * (p * MvPolynomial.X 1), hy2_mul_mem _⟩ : R) * ySq k =
              ⟨(MvPolynomial.X 1 : S) ^ 2 * p, hy2_mul_mem p⟩ * yCube k := by
            apply Subtype.ext; simp [xSq, xCube, xyProd, ySq, yCube]; ring
          calc iR ⟨(MvPolynomial.X 1 : S) ^ 2 * (p * MvPolynomial.X 1), hy2_mul_mem _⟩
              = iR ⟨(MvPolynomial.X 1 : S) ^ 2 * (p * MvPolynomial.X 1), hy2_mul_mem _⟩ * (iR (ySq k) * invY2) := by
                  rw [hinvY2, mul_one]
            _ = iR (⟨(MvPolynomial.X 1 : S) ^ 2 * (p * MvPolynomial.X 1), hy2_mul_mem _⟩ * ySq k) * invY2 := by
                  rw [map_mul, mul_assoc]
            _ = iR (⟨(MvPolynomial.X 1 : S) ^ 2 * p, hy2_mul_mem p⟩ * yCube k) * invY2 := by rw [h1]
            _ = iR ⟨(MvPolynomial.X 1 : S) ^ 2 * p, hy2_mul_mem p⟩ * (iR (yCube k) * invY2) := by
                  rw [map_mul, mul_assoc]
    intro r
    have hmul : iR (ySq k) * g (blowupChart2 k r) = iR (ySq k) * iR r := by
      have h1 : iR (ySq k) * j (r : S) = iR ⟨(MvPolynomial.X 1 : S) ^ 2 * (r : S), hy2_mul_mem r.1⟩ :=
        (h_on_S r.1).symm
      have h2 : (⟨(MvPolynomial.X 1 : S) ^ 2 * (r : S), hy2_mul_mem r.1⟩ : R) = ySq k * r := by
        apply Subtype.ext; rfl
      rw [h2, map_mul] at h1
      exact h1
    calc g (blowupChart2 k r)
        = (iR (ySq k) * invY2) * g (blowupChart2 k r) := by rw [hinvY2, one_mul]
      _ = invY2 * (iR (ySq k) * g (blowupChart2 k r)) := by ring
      _ = invY2 * (iR (ySq k) * iR r) := by rw [hmul]
      _ = (iR (ySq k) * invY2) * iR r := by ring
      _ = iR r := by rw [hinvY2, one_mul]
  have hψφ : ψ.comp φ = RingHom.id LR := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (ySq k))
    ext r
    change ψ (φ (iR r)) = iR r
    rw [hφ, hψ, hg_chart]
  have hφψ : φ.comp ψ = RingHom.id LS := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 1 : S))
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (ψ (iS (MvPolynomial.C c))) = iS (MvPolynomial.C c)
      rw [hψ]
      dsimp only [g]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hφ]
      congr 1
      simp [blowupChart2, pinchedC]
    · intro j
      change φ (ψ (iS (MvPolynomial.X j))) = iS (MvPolynomial.X j)
      rw [hψ]
      fin_cases j
      · have hg0 : g (MvPolynomial.X 0 : S) = sImg := by
          dsimp only [g]; rw [MvPolynomial.eval₂Hom_X']; rfl
        change φ (g (MvPolynomial.X 0)) = iS (MvPolynomial.X 0)
        rw [hg0]
        dsimp only [sImg]
        rw [map_mul, hφ]
        have hinv_img : φ invY2 * iS ((MvPolynomial.X 1 : S) ^ 2) = 1 := by
          have h1 := congrArg φ hinvY2
          rw [map_mul, map_one, hφ] at h1
          have h2 : blowupChart2 k (ySq k) = (MvPolynomial.X 1 : S) ^ 2 := by
            simp [blowupChart2, ySq]
          rw [h2, mul_comm] at h1
          exact h1
        have h3 : blowupChart2 k (xyProd k) = (MvPolynomial.X 0 : S) * (MvPolynomial.X 1 : S) ^ 2 := by
          simp [blowupChart2, xyProd]; ring
        rw [h3]
        calc iS ((MvPolynomial.X 0 : S) * (MvPolynomial.X 1 : S) ^ 2) * φ invY2
            = iS (MvPolynomial.X 0 : S) * (φ invY2 * iS ((MvPolynomial.X 1 : S) ^ 2)) := by
                rw [map_mul]; ring
          _ = iS (MvPolynomial.X 0 : S) := by rw [hinv_img, mul_one]
      · have hg1 : g (MvPolynomial.X 1 : S) = tImg := by
          dsimp only [g]; rw [MvPolynomial.eval₂Hom_X']; rfl
        change φ (g (MvPolynomial.X 1)) = iS (MvPolynomial.X 1)
        rw [hg1]
        dsimp only [tImg]
        rw [map_mul, hφ]
        have hinv_img : φ invY2 * iS ((MvPolynomial.X 1 : S) ^ 2) = 1 := by
          have h1 := congrArg φ hinvY2
          rw [map_mul, map_one, hφ] at h1
          have h2 : blowupChart2 k (ySq k) = (MvPolynomial.X 1 : S) ^ 2 := by
            simp [blowupChart2, ySq]
          rw [h2, mul_comm] at h1
          exact h1
        have h3 : blowupChart2 k (yCube k) = (MvPolynomial.X 1 : S) ^ 3 := by
          simp [blowupChart2, yCube]
        rw [h3]
        calc iS ((MvPolynomial.X 1 : S) ^ 3) * φ invY2
            = iS (MvPolynomial.X 1 : S) * (φ invY2 * iS ((MvPolynomial.X 1 : S) ^ 2)) := by
                rw [pow_succ, map_mul]; ring
          _ = iS (MvPolynomial.X 1 : S) := by rw [hinv_img, mul_one]
  exact ⟨RingEquiv.ofRingHom φ ψ hφψ hψφ, hφ⟩

theorem OMA.solution : type_of% @OMA.S_mo_378031.main := by
  intro k _
  exact ⟨inferInstance, inferInstance, not_isIntegrallyClosed_pinched k,
    ker_evalOrigin_isMaximal k, span_X_isPrime k 0, span_X_isPrime k 1,
    mem_ker_evalOrigin_props k, loc_iso_1 k, loc_iso_2 k⟩
