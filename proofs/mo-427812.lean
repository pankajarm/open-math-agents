import OMAStatements.S_mo_427812
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.PowerSeries.Inverse

namespace OMA.S_mo_427812

open scoped BigOperators

-- ============================================================================
-- Section 1: Weighted monomials & universal generating-function identity
-- ============================================================================

/-- The finite set of exponent vectors `d : Fin r →₀ ℕ` of weighted degree `n`. -/
noncomputable def weightedMonomials {r : ℕ} (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset (fun i : Fin r => Finset.range (n + 1))).image (Finsupp.equivFunOnFinite.symm)
    |>.filter (fun d => Finsupp.weight w d = n)

private lemma mem_weightedMonomials {r : ℕ} (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ)
    (d : Fin r →₀ ℕ) :
    d ∈ weightedMonomials w hw n ↔ Finsupp.weight w d = n := by
  simp only [weightedMonomials, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hd
    refine ⟨⟨d, fun i => ?_, Finsupp.equivFunOnFinite.symm_apply_apply d⟩, hd⟩
    have hle : d i ≤ Finsupp.weight w d := by
      have h1 : d i * w i ≤ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        simp only [smul_eq_mul]
        by_cases hi : i ∈ d.support
        · exact Finset.single_le_sum (f := fun j => d j * w j) (fun j _ => Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      have h2 : d i ≤ d i * w i := Nat.le_mul_of_pos_right (d i) (hw i)
      exact le_trans h2 h1
    omega

/-- The weighted generating series `∑_n (∑_{wt(d) = n} ∏_i λ_i^{d_i}) X^n`. -/
noncomputable def weightedGenSeries {R : Type*} [CommRing R] {r : ℕ}
    (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) (lam : Fin r → R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ d ∈ weightedMonomials w hw n, ∏ i : Fin r, (lam i) ^ (d i)

/-- Universal geometric-product identity:
`(∏_i (1 - λ_i X^{w_i})) * (∑_n (∑_{wt(d)=n} ∏_i λ_i^{d_i}) X^n) = 1`. -/
private lemma weighted_prod_mul_genSeries {R : Type*} [CommRing R] :
    ∀ (r : ℕ) (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) (lam : Fin r → R),
      (∏ i : Fin r, (1 - PowerSeries.C (lam i) * PowerSeries.X ^ w i)) *
        weightedGenSeries w hw lam = 1 := by
  intro r
  induction r with
  | zero =>
    intro w hw lam
    ext n
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, weightedGenSeries,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn
      have hcard : weightedMonomials w hw 0 = {0} := by
        ext d
        simp only [mem_weightedMonomials, Finset.mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · intro hd; subst hd; simp [Finsupp.weight_apply]
      rw [hcard, Finset.sum_singleton]
    · have hempty : weightedMonomials w hw n = ∅ := by
        ext d
        simp only [mem_weightedMonomials, Finset.notMem_empty, iff_false]
        have h0 : d = 0 := by ext i; exact Fin.elim0 i
        subst h0
        simp [Finsupp.weight_apply, Ne.symm hn]
      rw [hempty, Finset.sum_empty]
  | succ r ih =>
    intro w hw lam
    let w' : Fin r → ℕ := fun i => w i.castSucc
    let hw' : ∀ i, 0 < w' i := fun i => hw i.castSucc
    let lam' : Fin r → R := fun i => lam i.castSucc
    let a : R := lam (Fin.last r)
    let k : ℕ := w (Fin.last r)
    have hk : 0 < k := hw (Fin.last r)
    let geo : PowerSeries R := PowerSeries.mk fun n =>
      if k ∣ n then a ^ (n / k) else 0
    have hgeo : (1 - PowerSeries.C a * PowerSeries.X ^ k) * geo = 1 := by
      ext n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
      have hmul : PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X ^ k * geo) =
          if k ≤ n then a * PowerSeries.coeff (n - k) geo else 0 := by
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        split_ifs <;> simp
      rw [hmul]
      simp only [geo, PowerSeries.coeff_mk]
      by_cases hn0 : n = 0
      · subst hn0
        have hnot : ¬ k ≤ 0 := by omega
        simp [hnot]
      · simp only [hn0, ↓reduceIte]
        by_cases hkn : k ≤ n
        · simp only [hkn, ↓reduceIte]
          by_cases hdvd : k ∣ n
          · have hdvd' : k ∣ n - k := Nat.dvd_sub hdvd (dvd_refl k)
            simp only [hdvd, hdvd', ↓reduceIte]
            have hdiv : n / k = (n - k) / k + 1 := by
              obtain ⟨m, rfl⟩ := hdvd
              cases m with
              | zero => simp at hn0
              | succ m =>
                have : k * (m + 1) - k = k * m := by rw [Nat.mul_succ]; omega
                rw [this, Nat.mul_div_cancel_left _ hk, Nat.mul_div_cancel_left _ hk]
            rw [hdiv, pow_succ', sub_self]
          · have hdvd' : ¬ k ∣ n - k := by
              intro h; apply hdvd
              have : n = (n - k) + k := (Nat.sub_add_cancel hkn).symm
              rw [this]; exact dvd_add h (dvd_refl k)
            simp [hdvd, hdvd']
        · have hdvd : ¬ k ∣ n := by
            intro h; exact hkn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
          simp [hkn, hdvd]
    have hfact : weightedGenSeries w hw lam = weightedGenSeries w' hw' lam' * geo := by
      ext n
      simp only [weightedGenSeries, geo, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      -- Bijection between weightedMonomials w hw n and ∑_{(p,q) ∈ antidiagonal n, k ∣ q} weightedMonomials w' hw' p
      let split : (Fin (r + 1) →₀ ℕ) → (Fin r →₀ ℕ) × ℕ := fun d =>
        (Finsupp.equivFunOnFinite.symm (fun i => d i.castSucc), d (Fin.last r))
      let join : (Fin r →₀ ℕ) × ℕ → (Fin (r + 1) →₀ ℕ) := fun p =>
        Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => p.1 i) p.2)
      have hjoin_split : ∀ d, join (split d) = d := by
        intro d; ext i
        dsimp [join, split]
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc]
      have hsplit_join : ∀ p, split (join p) = p := by
        rintro ⟨d', m⟩
        ext i
        · simp [split, join, Fin.snoc_castSucc]
        · simp [split, join, Fin.snoc_last]
      have hwt : ∀ d : Fin (r + 1) →₀ ℕ,
          Finsupp.weight w d = Finsupp.weight w' (split d).1 + (split d).2 * k := by
        intro d
        rw [Finsupp.weight_apply, Finsupp.weight_apply,
          Finsupp.sum_fintype d (fun i c => c • w i) (fun i => zero_smul ℕ (w i)),
          Finsupp.sum_fintype (split d).1 (fun i c => c • w' i) (fun i => zero_smul ℕ (w' i))]
        simp only [smul_eq_mul, Fin.sum_univ_castSucc]
        rfl
      have hprod : ∀ d : Fin (r + 1) →₀ ℕ,
          (∏ i : Fin (r + 1), (lam i) ^ (d i)) =
            (∏ i : Fin r, (lam' i) ^ ((split d).1 i)) * a ^ (split d).2 := by
        intro d
        rw [Fin.prod_univ_castSucc]
        rfl
      symm
      calc ∑ pq ∈ Finset.antidiagonal n,
            (∑ d' ∈ weightedMonomials w' hw' pq.1, ∏ i : Fin r, (lam' i) ^ (d' i)) *
              (if k ∣ pq.2 then a ^ (pq.2 / k) else 0)
          = ∑ pq ∈ Finset.antidiagonal n,
            ∑ d' ∈ weightedMonomials w' hw' pq.1,
              if k ∣ pq.2 then (∏ i : Fin r, (lam' i) ^ (d' i)) * a ^ (pq.2 / k) else 0 := by
            congr 1; ext pq
            rw [Finset.sum_mul]
            congr 1; ext d'
            split_ifs <;> simp
        _ = ∑ pq ∈ (Finset.antidiagonal n).filter (fun pq => k ∣ pq.2),
            ∑ d' ∈ weightedMonomials w' hw' pq.1,
              (∏ i : Fin r, (lam' i) ^ (d' i)) * a ^ (pq.2 / k) := by
            rw [Finset.sum_filter]
            congr 1; ext pq
            split_ifs with h
            · simp [h]
            · simp [h]
        _ = ∑ x ∈ ((Finset.antidiagonal n).filter (fun pq => k ∣ pq.2)).sigma
              (fun pq => weightedMonomials w' hw' pq.1),
              (∏ i : Fin r, (lam' i) ^ (x.2 i)) * a ^ (x.1.2 / k) := by
            rw [Finset.sum_sigma]
        _ = ∑ d ∈ weightedMonomials w hw n, ∏ i : Fin (r + 1), (lam i) ^ (d i) := by
            refine Finset.sum_bij (fun x _ => join (x.2, x.1.2 / k)) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
                mem_weightedMonomials] at hx ⊢
              rw [hwt, hsplit_join]
              dsimp only
              have hmul : x.1.2 / k * k = x.1.2 := Nat.div_mul_cancel hx.1.2
              omega
            · intro x1 hx1 x2 hx2 heq
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
                mem_weightedMonomials] at hx1 hx2
              have hs := congrArg split heq
              rw [hsplit_join, hsplit_join] at hs
              have h2 : x1.2 = x2.2 := congrArg Prod.fst hs
              have hq : x1.1.2 / k = x2.1.2 / k := congrArg Prod.snd hs
              have h12 : x1.1.2 = x2.1.2 := by
                rw [← Nat.div_mul_cancel hx1.1.2, ← Nat.div_mul_cancel hx2.1.2, hq]
              have h11 : x1.1.1 = x2.1.1 := by omega
              rcases x1 with ⟨⟨p1, q1⟩, d1⟩
              rcases x2 with ⟨⟨p2, q2⟩, d2⟩
              dsimp at h2 h12 h11
              subst h2; subst h12; subst h11; rfl
            · intro d hd
              rw [mem_weightedMonomials] at hd
              refine ⟨⟨(Finsupp.weight w' (split d).1, (split d).2 * k), (split d).1⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
                  mem_weightedMonomials]
                refine ⟨⟨by rw [← hwt]; exact hd, dvd_mul_left k _⟩, trivial⟩
              · dsimp
                rw [Nat.mul_div_cancel _ hk]
                exact hjoin_split d
            · intro x _
              rw [hprod, hsplit_join]
    rw [Fin.prod_univ_castSucc, hfact]
    calc (∏ i : Fin r, (1 - PowerSeries.C (lam' i) * PowerSeries.X ^ w' i)) *
            (1 - PowerSeries.C a * PowerSeries.X ^ k) *
            (weightedGenSeries w' hw' lam' * geo)
        = ((∏ i : Fin r, (1 - PowerSeries.C (lam' i) * PowerSeries.X ^ w' i)) *
            weightedGenSeries w' hw' lam') *
            ((1 - PowerSeries.C a * PowerSeries.X ^ k) * geo) := by ring
      _ = 1 * 1 := by rw [ih w' hw' lam', hgeo]
      _ = 1 := one_mul 1

-- ============================================================================
-- Section 2: Basis & finrank of weightedHomogeneousSubmodule
-- ============================================================================

private noncomputable def weightedMonomialBasis {r : ℕ} (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    Module.Basis (weightedMonomials w hw n) ℚ (MvPolynomial.weightedHomogeneousSubmodule ℚ w n) :=
  Module.Basis.mk
    (v := fun d => ⟨MvPolynomial.monomial d.1 1, by
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      exact MvPolynomial.isWeightedHomogeneous_monomial w d.1 1
        ((mem_weightedMonomials w hw n d.1).mp d.2)⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : (∑ d : weightedMonomials w hw n, c d • MvPolynomial.monomial d.1 (1 : ℚ)) = 0 := by
        have := congrArg Subtype.val hc
        simpa [Submodule.coe_sum, Submodule.coe_smul] using this
      have hcoeff := congrArg (MvPolynomial.coeff i.1) h0
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        smul_eq_mul, mul_ite, mul_one, mul_zero, MvPolynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single i] at hcoeff
      · simpa using hcoeff
      · intro j _ hji
        have : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi)
    (by
      rintro ⟨p, hp⟩ _
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
      have hp_eq : p = ∑ d ∈ p.support, MvPolynomial.coeff d p • MvPolynomial.monomial d (1 : ℚ) := by
        conv_lhs => rw [p.as_sum]
        congr 1; ext d
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hsub : p.support ⊆ weightedMonomials w hw n := by
        intro d hd
        rw [mem_weightedMonomials]
        exact hp (MvPolynomial.mem_support_iff.mp hd)
      have hmem : (⟨p, hp⟩ : MvPolynomial.weightedHomogeneousSubmodule ℚ w n) =
          ∑ d : weightedMonomials w hw n,
            MvPolynomial.coeff d.1 p • ⟨MvPolynomial.monomial d.1 1, by
              rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
              exact MvPolynomial.isWeightedHomogeneous_monomial w d.1 1
                ((mem_weightedMonomials w hw n d.1).mp d.2)⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul]
        conv_lhs => rw [hp_eq]
        symm
        rw [Finset.sum_coe_sort (weightedMonomials w hw n)
          (fun d => MvPolynomial.coeff d p • MvPolynomial.monomial d (1 : ℚ))]
        exact (Finset.sum_subset hsub (fun d _ hd => by
          simp [MvPolynomial.notMem_support_iff.mp hd])).symm
      rw [hmem]
      exact Submodule.sum_mem _ (fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)))

private lemma finrank_weightedHomogeneous {r : ℕ} (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    Module.finrank ℚ (MvPolynomial.weightedHomogeneousSubmodule ℚ w n) =
      (weightedMonomials w hw n).card := by
  rw [Module.finrank_eq_card_basis (weightedMonomialBasis w hw n), Fintype.card_coe]

private lemma isWeightedHomogeneous_smul {R : Type*} [CommSemiring R] {r : ℕ} (w : Fin r → ℕ)
    {p : MvPolynomial (Fin r) R} {n : ℕ} (c : R) (hp : MvPolynomial.IsWeightedHomogeneous w p n) :
    MvPolynomial.IsWeightedHomogeneous w (c • p) n := by
  rw [← MvPolynomial.mem_weightedHomogeneousSubmodule] at hp ⊢
  exact Submodule.smul_mem _ c hp

private lemma linearPolyAction_preserves_hom {r : ℕ} (w : Fin r → ℕ)
    (g : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ))
    (gw : ∀ i j : Fin r, w j ≠ w i → g (Pi.single i 1) j = 0)
    (n : ℕ) (p : MvPolynomial (Fin r) ℚ)
    (hp : p ∈ MvPolynomial.weightedHomogeneousSubmodule ℚ w n) :
    (linearPolyAction g).toLinearMap p ∈ MvPolynomial.weightedHomogeneousSubmodule ℚ w n := by
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp ⊢
  have hX : ∀ i : Fin r, MvPolynomial.IsWeightedHomogeneous w
      (∑ j : Fin r, (g (Pi.single i 1) j) • (MvPolynomial.X j : MvPolynomial (Fin r) ℚ)) (w i) := by
    intro i
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro j _
    by_cases hj : w j = w i
    · rw [← hj]
      exact isWeightedHomogeneous_smul w _ (MvPolynomial.isWeightedHomogeneous_X ℚ w j)
    · rw [gw i j hj, zero_smul]
      exact MvPolynomial.isWeightedHomogeneous_zero ℚ w (w i)
  rw [AlgHom.toLinearMap_apply, p.as_sum, map_sum]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro d hd
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hhd : Finsupp.weight w d = n := hp (MvPolynomial.mem_support_iff.mp hd)
  rw [← hhd]
  have hC : MvPolynomial.IsWeightedHomogeneous w
      (linearPolyAction g (MvPolynomial.C (MvPolynomial.coeff d p))) 0 := by
    simp only [linearPolyAction, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact isWeightedHomogeneous_smul w _ (MvPolynomial.isWeightedHomogeneous_one ℚ w)
  have hP : MvPolynomial.IsWeightedHomogeneous w
      (∏ i ∈ d.support, linearPolyAction g (MvPolynomial.X i ^ d i))
      (Finsupp.weight w d) := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have : ∀ s : Finset (Fin r), MvPolynomial.IsWeightedHomogeneous w
        (∏ i ∈ s, linearPolyAction g (MvPolynomial.X i ^ d i))
        (∑ i ∈ s, d i * w i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact MvPolynomial.isWeightedHomogeneous_one ℚ w
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow]
        have ha1 : MvPolynomial.IsWeightedHomogeneous w
            (linearPolyAction g (MvPolynomial.X a) ^ d a) (d a * w a) := by
          simpa [linearPolyAction, MvPolynomial.aeval_X, smul_eq_mul] using (hX a).pow (d a)
        simpa [add_comm] using ha1.mul ih
    exact this d.support
  simpa [zero_add] using hC.mul hP

-- ============================================================================
-- Section 3: Part (1) — Free weighted polynomial algebra
-- ============================================================================

private lemma poly_prod_ne_zero {r : ℕ} (w : Fin r → ℕ) (hw : ∀ i, 0 < w i) :
    (∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i)) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_zero] at h0
  have h1 : ∀ i : Fin r, (0 : ℚ) ^ w i = 0 := fun i => zero_pow (Nat.ne_of_gt (hw i))
  simp [h1] at h0

private lemma part1 (r : ℕ) (w : Fin r → ℕ) (hw : ∀ i : Fin r, 0 < w i) :
    ((∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i) : Polynomial ℚ) : PowerSeries ℚ) *
        poincareSeries (MvPolynomial.weightedHomogeneousSubmodule ℚ w) = 1 ∧
    IsRationalSeries (poincareSeries (MvPolynomial.weightedHomogeneousSubmodule ℚ w)) := by
  have hser : poincareSeries (MvPolynomial.weightedHomogeneousSubmodule ℚ w) =
      weightedGenSeries w hw (fun _ => (1 : ℚ)) := by
    ext n
    simp only [poincareSeries, weightedGenSeries, PowerSeries.coeff_mk, one_pow,
      Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      finrank_weightedHomogeneous w hw n]
  have hprod : ((∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i) : Polynomial ℚ) : PowerSeries ℚ) =
      ∏ i : Fin r, (1 - PowerSeries.C (1 : ℚ) * PowerSeries.X ^ w i) := by
    change Polynomial.coeToPowerSeries.ringHom (∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i)) = _
    simp [map_prod, map_sub, map_one, map_pow, Polynomial.coe_X]
  have hmul : ((∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i) : Polynomial ℚ) : PowerSeries ℚ) *
      poincareSeries (MvPolynomial.weightedHomogeneousSubmodule ℚ w) = 1 := by
    rw [hprod, hser]
    exact weighted_prod_mul_genSeries r w hw (fun _ => 1)
  exact ⟨hmul, 1, ∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ w i),
    poly_prod_ne_zero w hw, by rw [hmul]; simp⟩

-- ============================================================================
-- Section 4: Part (2) — Reynolds averaging, Fourier diagonalization & Molien
-- ============================================================================

-- Helper: trace of an idempotent linear map equals finrank of its range
private lemma trace_idempotent {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (P : V →ₗ[ℚ] V) (hP : P ∘ₗ P = P) :
    LinearMap.trace ℚ V P = (Module.finrank ℚ (LinearMap.range P) : ℚ) := by
  classical
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hx
      rw [LinearMap.mem_ker] at hx
      have h1 : P (P y) = P y := LinearMap.congr_fun hP y
      rw [← h1, hx]
    · rw [codisjoint_iff]
      ext x
      simp only [Submodule.mem_top, iff_true, Submodule.mem_sup]
      refine ⟨P x, ⟨x, rfl⟩, x - P x, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub]
      have hPx : P (P x) = P x := LinearMap.congr_fun hP x
      rw [hPx, sub_self]
  let b1 := Module.Basis.ofVectorSpace ℚ (LinearMap.range P)
  let b2 := Module.Basis.ofVectorSpace ℚ (LinearMap.ker P)
  haveI : Finite (Module.Basis.ofVectorSpaceIndex ℚ (LinearMap.range P)) := Module.Finite.finite_basis b1
  haveI : Finite (Module.Basis.ofVectorSpaceIndex ℚ (LinearMap.ker P)) := Module.Finite.finite_basis b2
  letI : Fintype (Module.Basis.ofVectorSpaceIndex ℚ (LinearMap.range P)) := Fintype.ofFinite _
  letI : Fintype (Module.Basis.ofVectorSpaceIndex ℚ (LinearMap.ker P)) := Fintype.ofFinite _
  let e : (LinearMap.range P × LinearMap.ker P) ≃ₗ[ℚ] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b := (b1.prod b2).map e
  rw [LinearMap.trace_eq_matrix_trace ℚ b P, Matrix.trace]
  rw [Fintype.sum_sum_type]
  have h1 : ∀ i, LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hbi : b (Sum.inl i) = (b1 i : V) := by
      simp [b, e, Module.Basis.prod_apply_inl_fst]
    have hPbi : P (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi]
      rcases (b1 i).2 with ⟨y, hy⟩
      rw [← hy]
      exact LinearMap.congr_fun hP y
    rw [hPbi, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j, LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hbj : b (Sum.inr j) = (b2 j : V) := by
      simp [b, e]
    have hPbj : P (b (Sum.inr j)) = 0 := by
      rw [hbj]; exact (b2 j).2
    rw [hPbj, map_zero, Finsupp.zero_apply]
  simp only [Matrix.diag_apply, h1, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    mul_zero, add_zero]
  rw [Module.finrank_eq_card_basis b1]

-- Reynolds operator on a finite-dimensional ℚ-module with a finite group action
private lemma finrank_fixed_eq_avg_trace {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    {G : Type*} [Group G] [Fintype G] (ρ : G →* (V →ₗ[ℚ] V)) :
    (Module.finrank ℚ (⨅ g : G, LinearMap.ker (ρ g - LinearMap.id) : Submodule ℚ V) : ℚ) =
      ((Fintype.card G : ℚ)⁻¹) * ∑ g : G, LinearMap.trace ℚ V (ρ g) := by
  have hGpos : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let R : V →ₗ[ℚ] V := (Fintype.card G : ℚ)⁻¹ • ∑ g : G, ρ g
  have hR_comp : ∀ h : G, ρ h ∘ₗ R = R := by
    intro h
    ext v
    simp only [R, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    have hmul : ∀ g : G, ρ h (ρ g v) = ρ (h * g) v := fun g => by
      rw [map_mul]; rfl
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  have hR_idem : R ∘ₗ R = R := by
    ext v
    simp only [LinearMap.comp_apply]
    calc R (R v) = (Fintype.card G : ℚ)⁻¹ • ∑ h : G, ρ h (R v) := by
          simp only [R, LinearMap.smul_apply, LinearMap.sum_apply]
      _ = (Fintype.card G : ℚ)⁻¹ • ∑ _h : G, R v := by
          congr 1; exact Finset.sum_congr rfl (fun h _ => LinearMap.congr_fun (hR_comp h) v)
      _ = (Fintype.card G : ℚ)⁻¹ • ((Fintype.card G : ℚ) • R v) := by
          simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
      _ = R v := by rw [smul_smul, inv_mul_cancel₀ hGpos, one_smul]
  have hR_range : LinearMap.range R = ⨅ g : G, LinearMap.ker (ρ g - LinearMap.id) := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨w, rfl⟩ g
      exact LinearMap.congr_fun (hR_comp g) w
    · intro hv
      refine ⟨v, ?_⟩
      simp only [R, LinearMap.smul_apply, LinearMap.sum_apply, hv, Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hGpos, one_smul]
  rw [← hR_range, ← trace_idempotent R hR_idem]
  simp only [R, map_smul, map_sum, smul_eq_mul]

-- Complex extension of a ℚ-linear map on Fin r → ℚ to Fin r → ℂ
private noncomputable def extendMatrixC {r : ℕ} (g : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) :
    (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
  Matrix.toLin' (Matrix.of fun j i => (g (Pi.single i 1) j : ℂ))

private lemma extendMatrixC_apply_single {r : ℕ} (g : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) (i j : Fin r) :
    extendMatrixC g (Pi.single i 1) j = (g (Pi.single i 1) j : ℂ) := by
  simp [extendMatrixC, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma extendMatrixC_mul {r : ℕ} (g h : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) :
    extendMatrixC (g * h) = extendMatrixC g ∘ₗ extendMatrixC h := by
  apply (Pi.basisFun ℂ (Fin r)).ext
  intro i
  ext j
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, extendMatrixC_apply_single]
  have h1 : (g * h) (Pi.single i 1) = g (h (Pi.single i 1)) := rfl
  rw [h1]
  have h2 : h (Pi.single i 1) = ∑ k : Fin r, (h (Pi.single i 1) k) • Pi.single k (1 : ℚ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [h2, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
  have h3 : extendMatrixC h (Pi.single i 1) = ∑ k : Fin r, (h (Pi.single i 1) k : ℂ) • Pi.single k (1 : ℂ) := by
    ext k; simp [extendMatrixC_apply_single, Finset.sum_apply, Pi.single_apply]
  rw [h3, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extendMatrixC_apply_single]

private lemma extendMatrixC_one {r : ℕ} :
    extendMatrixC (1 : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) = LinearMap.id := by
  apply (Pi.basisFun ℂ (Fin r)).ext
  intro i
  ext j
  simp only [Pi.basisFun_apply, extendMatrixC_apply_single, LinearEquiv.coe_one, id_eq,
    LinearMap.id_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma extendMatrixC_pow {r : ℕ} (g : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) (m : ℕ) :
    (extendMatrixC g) ^ m = extendMatrixC (g ^ m) := by
  induction m with
  | zero => exact extendMatrixC_one.symm
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, extendMatrixC_mul]; rfl

-- Fourier diagonalization of a finite-order weight-preserving endomorphism on Fin r → ℂ
private lemma exists_weight_eigenbasis {r : ℕ} (w : Fin r → ℕ)
    (T : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (m : ℕ) (hm : 0 < m)
    (hTm : T ^ m = LinearMap.id)
    (hTw : ∀ (i j : Fin r), w j ≠ w i → T (Pi.single i 1) j = 0) :
    ∃ (b : Module.Basis (Fin r) ℂ (Fin r → ℂ)) (lam : Fin r → ℂ),
      (∀ i : Fin r, T (b i) = lam i • b i) ∧
      (∀ i : Fin r, (lam i) ^ m = 1) ∧
      (∀ i j : Fin r, w j ≠ w i → b i j = 0) := by
  -- Primitive m-th root of unity ω = exp(2πi/m)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hωm : ω ^ m = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I :=
      mul_div_cancel₀ _ hmC
    rw [this]
    exact Complex.exp_two_pi_mul_I
  have hω_geom : ∀ k : ℕ, k < m → (∑ j : Fin m, (ω ^ k) ^ (j : ℕ)) = if k = 0 then (m : ℂ) else 0 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte]
      have hne1 : ω ^ k ≠ 1 := by
        intro h1
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have h2 : ((k : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
          linear_combination hn
        have h3 : (k : ℂ) / (m : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi h2
        have h4 : (k : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff hmC).mp h3
        have h5 : (k : ℤ) = n * (m : ℤ) := by exact_mod_cast h4
        have : 0 < (k : ℤ) ∧ (k : ℤ) < (m : ℤ) := ⟨by omega, by omega⟩
        have hdvd : (m : ℤ) ∣ (k : ℤ) := ⟨n, by linarith⟩
        have hle := Int.le_of_dvd this.1 hdvd
        omega
      have hmul : (ω ^ k - 1) * ∑ j : Fin m, (ω ^ k) ^ (j : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (ω ^ k) ^ j), mul_comm, geom_sum_mul]
        have : (ω ^ k) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hωm, one_pow]
        rw [this, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  -- For each weight d, consider the subspace V_d = {v | ∀ j, w j ≠ d → v j = 0}
  -- Decompose each V_d into eigenspaces ker(T - ω^k I) ∩ V_d via Fourier projections P_k
  let Vd (d : ℕ) : Submodule ℂ (Fin r → ℂ) :=
    { carrier := { v | ∀ j : Fin r, w j ≠ d → v j = 0 }
      add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ ha j hj => by simp [ha j hj] }
  have hT_Vd : ∀ d (v : Fin r → ℂ), v ∈ Vd d → T v ∈ Vd d := by
    intro d v hv j hj
    have hv_sum : v = ∑ i : Fin r, v i • Pi.single i (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_sum, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hwi : w i = d
    · rw [hTw i j (by omega), mul_zero]
    · rw [hv i hwi, zero_mul]
  have hTpow_Vd : ∀ d (k : ℕ) (v : Fin r → ℂ), v ∈ Vd d → (T ^ k) v ∈ Vd d := by
    intro d k v hv
    induction k with
    | zero => exact hv
    | succ k ih =>
      rw [pow_succ']
      exact hT_Vd d _ ih
  -- Fourier projection P_k = (1/m) ∑_{j < m} (ω^{-k})^j T^j
  let P (k : Fin m) : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    ((m : ℂ)⁻¹) • ∑ j : Fin m, (ω ^ ((m - k.val) % m)) ^ (j : ℕ) • (T ^ (j : ℕ))
  have hP_Vd : ∀ d (k : Fin m) (v : Fin r → ℂ), v ∈ Vd d → P k v ∈ Vd d := by
    intro d k v hv
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (hTpow_Vd d j.val v hv)
  have hP_eig : ∀ (k : Fin m) (v : Fin r → ℂ), T (P k v) = (ω ^ k.val) • P k v := by
    intro k v
    have hωinv : ω ^ ((m - k.val) % m) * ω ^ k.val = 1 := by
      rw [← pow_add]
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · have hmod : (m - k.val) % m = m - k.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod, Nat.sub_add_cancel (le_of_lt k.isLt), hωm]
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    rw [smul_comm (ω ^ k.val) ((m : ℂ)⁻¹)]
    congr 1
    rw [Finset.smul_sum]
    -- Reindex j ↦ (j + 1) mod m
    have hshift : ∀ j : Fin m, ((ω ^ ((m - k.val) % m)) ^ j.val) • T ((T ^ j.val) v) =
        (ω ^ k.val) • (((ω ^ ((m - k.val) % m)) ^ ((j.val + 1) % m)) • (T ^ ((j.val + 1) % m)) v) := by
      intro j
      rw [smul_smul]
      have hTstep : T ((T ^ j.val) v) = (T ^ ((j.val + 1) % m)) v := by
        by_cases hj : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hj, pow_succ']; rfl
        · have hjm : j.val + 1 = m := by omega
          rw [hjm, Nat.mod_self, pow_zero]
          have : T ((T ^ j.val) v) = (T ^ (j.val + 1)) v := by rw [pow_succ']; rfl
          rw [this, hjm, hTm]; rfl
      rw [hTstep]
      congr 1
      by_cases hj : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt hj, pow_succ, ← mul_assoc, mul_comm (ω ^ k.val), mul_assoc,
          mul_comm (ω ^ k.val), hωinv, mul_one]
      · have hjm : j.val + 1 = m := by omega
        rw [hjm, Nat.mod_self, pow_zero, mul_one]
        have : (ω ^ ((m - k.val) % m)) ^ j.val * (ω ^ ((m - k.val) % m)) = 1 := by
          rw [← pow_succ, hjm, ← pow_mul, mul_comm, pow_mul, hωm, one_pow]
        calc (ω ^ ((m - k.val) % m)) ^ j.val
            = (ω ^ ((m - k.val) % m)) ^ j.val * (ω ^ ((m - k.val) % m) * ω ^ k.val) := by
              rw [hωinv, mul_one]
          _ = ((ω ^ ((m - k.val) % m)) ^ j.val * ω ^ ((m - k.val) % m)) * ω ^ k.val := by ring
          _ = ω ^ k.val := by rw [this, one_mul]
    rw [Finset.sum_congr rfl (fun j _ => hshift j)]
    let e : Fin m ≃ Fin m :=
      { toFun := fun j => ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩
        invFun := fun j => ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm⟩
        left_inv := fun j => by
          ext; dsimp
          by_cases hj : j.val + 1 < m
          · rw [Nat.mod_eq_of_lt hj, show j.val + 1 + m - 1 = j.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · have hjm : j.val + 1 = m := by omega
            rw [hjm, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun j => by
          ext; dsimp
          have hlt := j.isLt
          by_cases hj : j.val = 0
          · rw [hj, zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega),
              show m - 1 + 1 = m by omega, Nat.mod_self]
          · rw [show j.val + m - 1 = (j.val - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show j.val - 1 < m by omega), show j.val - 1 + 1 = j.val by omega,
              Nat.mod_eq_of_lt hlt] }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hP_sum : ∀ v : Fin r → ℂ, (∑ k : Fin m, P k v) = v := by
    intro v
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin m,
        (∑ k : Fin m, ((ω ^ ((m - k.val) % m)) ^ j.val) • (T ^ j.val) v) =
          if j.val = 0 then (m : ℂ) • v else 0 := by
      intro j
      rw [← Finset.sum_smul]
      have hpow : ∀ k : Fin m, (ω ^ ((m - k.val) % m)) ^ j.val = (ω ^ j.val) ^ ((m - k.val) % m) :=
        fun k => by rw [← pow_mul, mul_comm, pow_mul]
      simp_rw [hpow]
      let e : Fin m ≃ Fin m :=
        { toFun := fun k => ⟨(m - k.val) % m, Nat.mod_lt _ hm⟩
          invFun := fun k => ⟨(m - k.val) % m, Nat.mod_lt _ hm⟩
          left_inv := fun k => by
            ext; dsimp
            have hlt := k.isLt
            by_cases hk : k.val = 0
            · simp [hk]
            · rw [Nat.mod_eq_of_lt (show m - k.val < m by omega),
                show m - (m - k.val) = k.val by omega, Nat.mod_eq_of_lt hlt]
          right_inv := fun k => by
            ext; dsimp
            have hlt := k.isLt
            by_cases hk : k.val = 0
            · simp [hk]
            · rw [Nat.mod_eq_of_lt (show m - k.val < m by omega),
                show m - (m - k.val) = k.val by omega, Nat.mod_eq_of_lt hlt] }
      have hsum_e : (∑ k : Fin m, (ω ^ j.val) ^ ((m - k.val) % m)) = ∑ k : Fin m, (ω ^ j.val) ^ k.val :=
        Fintype.sum_equiv e _ (fun k : Fin m => (ω ^ j.val) ^ k.val) (fun _ => rfl)
      rw [hsum_e, hω_geom j.val j.isLt]
      by_cases hj : j.val = 0
      · simp [hj]
      · simp [hj]
    simp_rw [hinner]
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp only [↓reduceIte, smul_smul]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)), one_smul]
    · intro j _ hj
      have : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- For each weight `d` in `w`, extract a basis of `Vd d` from eigenvectors!
  let weights := Finset.univ.image w
  have hVd_basis : ∀ d : ℕ, ∃ (bd : Module.Basis {i : Fin r // w i = d} ℂ (Vd d))
      (lamd : {i : Fin r // w i = d} → ℂ),
      (∀ i, T (bd i : Fin r → ℂ) = lamd i • (bd i : Fin r → ℂ)) ∧
      (∀ i, (lamd i) ^ m = 1) := by
    intro d
    let Sd : Set (Vd d) :=
      { v | ∃ (i : {i : Fin r // w i = d}) (k : Fin m),
        (v : Fin r → ℂ) = P k (Pi.single i.1 1) }
    have hSd_span : Submodule.span ℂ Sd = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨v, hv⟩ _
      have hv_eq : (⟨v, hv⟩ : Vd d) = ∑ i : {i : Fin r // w i = d},
          v i.1 • ⟨Pi.single i.1 1, fun j hj => by
            simp [show j ≠ i.1 by intro h; subst h; exact hj i.2]⟩ := by
        apply Subtype.ext
        ext j
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply]
        by_cases hj : w j = d
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro i _ hij
            have : j ≠ i.1 := fun h => hij (Subtype.ext h.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hv j hj]
          symm; apply Finset.sum_eq_zero
          intro i _; simp [show j ≠ i.1 by intro h; subst h; exact hj i.2]
      rw [hv_eq]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      have hsum : (⟨Pi.single i.1 1, fun j hj => by
            simp [show j ≠ i.1 by intro h; subst h; exact hj i.2]⟩ : Vd d) =
          ∑ k : Fin m, ⟨P k (Pi.single i.1 1), hP_Vd d k _ (fun j hj => by
            simp [show j ≠ i.1 by intro h; subst h; exact hj i.2])⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_sum]
        exact (hP_sum (Pi.single i.1 1)).symm
      rw [hsum]
      apply Submodule.sum_mem
      intro k _
      exact Submodule.subset_span ⟨i, k, rfl⟩
    obtain ⟨Id, hId_sub, hId_span, hId_indep⟩ := exists_linearIndependent ℂ Sd
    rw [hSd_span] at hId_span
    let bId : Module.Basis Id ℂ (Vd d) := Module.Basis.mk hId_indep (by rw [Subtype.range_coe, hId_span])
    have hId_fin : Finite Id := Module.Finite.finite_basis bId
    letI : Fintype Id := Fintype.ofFinite Id
    -- Standard basis of Vd d has cardinality #{i : Fin r // w i = d}
    let std_d : Module.Basis {i : Fin r // w i = d} ℂ (Vd d) :=
      Module.Basis.mk
        (v := fun i => ⟨Pi.single i.1 1, fun j hj => by
          simp [show j ≠ i.1 by intro h; subst h; exact hj i.2]⟩)
        (by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          have h0 := congrArg (fun x : Vd d => (x : Fin r → ℂ) i.1) hc
          simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Pi.single_apply, Submodule.coe_zero, Pi.zero_apply] at h0
          rw [Finset.sum_eq_single i] at h0
          · simpa using h0
          · intro j _ hji
            have : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h)
        (by
          rintro ⟨v, hv⟩ _
          have hv_eq : (⟨v, hv⟩ : Vd d) = ∑ i : {i : Fin r // w i = d},
              v i.1 • ⟨Pi.single i.1 1, fun j hj => by
                simp [show j ≠ i.1 by intro h; subst h; exact hj i.2]⟩ := by
            apply Subtype.ext; ext j
            simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Pi.single_apply]
            by_cases hj : w j = d
            · rw [Finset.sum_eq_single ⟨j, hj⟩]
              · simp
              · intro i _ hij
                have : j ≠ i.1 := fun h => hij (Subtype.ext h.symm)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [hv j hj]; symm; apply Finset.sum_eq_zero
              intro i _; simp [show j ≠ i.1 by intro h; subst h; exact hj i.2]
          rw [hv_eq]
          exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
    have hcard_d : Fintype.card Id = Fintype.card {i : Fin r // w i = d} := by
      rw [← Module.finrank_eq_card_basis bId, ← Module.finrank_eq_card_basis std_d]
    let e_d : {i : Fin r // w i = d} ≃ Id := (Fintype.equivOfCardEq hcard_d).symm
    let bd := bId.reindex e_d.symm
    have hmem : ∀ i : {i : Fin r // w i = d}, ∃ k : Fin m, T (bd i : Fin r → ℂ) = (ω ^ k.val) • (bd i : Fin r → ℂ) := by
      intro i
      have h1 : (bd i : Vd d) ∈ Sd := by
        have : bd i = (e_d i : Vd d) := by simp [bd, bId]
        rw [this]
        exact hId_sub (e_d i).2
      rcases h1 with ⟨j, k, hjk⟩
      refine ⟨k, ?_⟩
      rw [hjk]
      exact hP_eig k (Pi.single j.1 1)
    choose kd hkd using hmem
    refine ⟨bd, fun i => ω ^ (kd i).val, hkd, fun i => ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, hωm, one_pow]
  choose bd lamd hbd_eig hbd_pow using hVd_basis
  -- Assemble the global basis b : Fin r → (Fin r → ℂ)
  let bvec : Fin r → (Fin r → ℂ) := fun i => (bd (w i) ⟨i, rfl⟩ : Fin r → ℂ)
  let lam : Fin r → ℂ := fun i => lamd (w i) ⟨i, rfl⟩
  have hb_w : ∀ i j : Fin r, w j ≠ w i → bvec i j = 0 := fun i j hj =>
    (bd (w i) ⟨i, rfl⟩).2 j hj
  have hb_indep : LinearIndependent ℂ bvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsub : ∀ d : ℕ, (∑ j : {j : Fin r // w j = d}, c j.1 • bd d j) = 0 := by
      intro d
      have h0 : (∑ j : {j : Fin r // w j = d}, c j.1 • (bd d j : Fin r → ℂ)) = 0 := by
        ext k
        by_cases hk : w k = d
        · have hck := congrFun hc k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck ⊢
          rw [← hck]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => w j = d)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ w j = d), c j * bvec j k = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_filter] at hj
            rw [hb_w j k (by omega), mul_zero]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_univ _
          · intro j1 _ j2 _ h; exact congrArg Subtype.val h
          · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by ext; rfl⟩
          · intro j hj
            have hbd_eq : ∀ (d' : ℕ) (k' : Fin r) (hk' : w k' = d'), (bd d' ⟨k', hk'⟩ : Fin r → ℂ) = bvec k' :=
              fun d' k' hk' => by subst hk'; rfl
            rw [hbd_eq d j (Finset.mem_filter.mp hj).2]
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          apply Finset.sum_eq_zero
          intro j _
          rw [(bd d j).2 k hk, mul_zero]
      exact Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using h0)
    have hli := (Fintype.linearIndependent_iff.mp (bd (w i)).linearIndependent)
      (fun j : {j : Fin r // w j = w i} => c j.1) (hsub (w i)) ⟨i, rfl⟩
    exact hli
  let b : Module.Basis (Fin r) ℂ (Fin r → ℂ) :=
    Module.Basis.mk hb_indep (by
      intro v _
      have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      let v0 : Vd (w i) := ⟨Pi.single i 1, fun j hj => by
        simp [show j ≠ i by intro h; subst h; exact hj rfl]⟩
      have hmem : v0 ∈ Submodule.span ℂ (Set.range (bd (w i))) := by
        rw [(bd (w i)).span_eq]; trivial
      have hrepr := (bd (w i)).sum_repr v0
      have hval := congrArg Subtype.val hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
      change (v0 : Fin r → ℂ) ∈ Submodule.span ℂ (Set.range bvec)
      rw [← hval]
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      have hbd_eq : ∀ (d : ℕ) (k : Fin r) (hk : w k = d), (bd d ⟨k, hk⟩ : Fin r → ℂ) = bvec k := by
        intro d k hk; subst hk; rfl
      rw [hbd_eq (w i) j.1 j.2]
      exact Submodule.subset_span ⟨j.1, rfl⟩)
  refine ⟨b, lam, ?_, ?_, ?_⟩
  · intro i
    have : b i = bvec i := by simp [b]
    rw [this]
    exact hbd_eig (w i) ⟨i, rfl⟩
  · intro i
    exact hbd_pow (w i) ⟨i, rfl⟩
  · intro i j hj
    have : b i = bvec i := by simp [b]
    rw [this]
    exact hb_w i j hj

-- The trace of linearPolyAction (ρ g) on weightedHomogeneousSubmodule ℚ w n
-- equals the trace of its complexification, which equals ∑_{wt(d)=n} ∏_i λ_i^{d_i}.
private lemma trace_linearPolyAction_eq {r : ℕ} (w : Fin r → ℕ) (hw : ∀ i, 0 < w i)
    (g : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ))
    (gw : ∀ i j : Fin r, w j ≠ w i → g (Pi.single i 1) j = 0)
    (m : ℕ) (hm : 0 < m) (hgm : g ^ m = 1) :
    ∃ lam : Fin r → ℂ, (∀ i, (lam i) ^ m = 1) ∧
      ∀ n : ℕ,
        let f_n : MvPolynomial.weightedHomogeneousSubmodule ℚ w n →ₗ[ℚ]
            MvPolynomial.weightedHomogeneousSubmodule ℚ w n :=
          (linearPolyAction g).toLinearMap.restrict (linearPolyAction_preserves_hom w g gw n)
        (LinearMap.trace ℚ (MvPolynomial.weightedHomogeneousSubmodule ℚ w n) f_n : ℂ) =
          ∑ d ∈ weightedMonomials w hw n, ∏ i : Fin r, (lam i) ^ (d i) := by
  have hTm : (extendMatrixC g) ^ m = LinearMap.id := by
    rw [extendMatrixC_pow, hgm, extendMatrixC_one]
  have hTw : ∀ i j : Fin r, w j ≠ w i → extendMatrixC g (Pi.single i 1) j = 0 := by
    intro i j hj
    rw [extendMatrixC_apply_single, gw i j hj, Rat.cast_zero]
  obtain ⟨b, lam, hb_eig, hb_pow, hb_w⟩ := exists_weight_eigenbasis w (extendMatrixC g) m hm hTm hTw
  refine ⟨lam, hb_pow, fun n => ?_⟩
  -- Define the complexified linear action on MvPolynomial (Fin r) ℂ
  let actC : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    MvPolynomial.aeval fun i => ∑ j : Fin r, (g (Pi.single i 1) j : ℂ) • MvPolynomial.X j
  -- Change of variables φ : MvPolynomial (Fin r) ℂ ≃ₐ[ℂ] MvPolynomial (Fin r) ℂ sending X_i ↦ ∑_j (b i j) X_j
  let φ_to : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    MvPolynomial.aeval fun i => ∑ j : Fin r, (b i j) • MvPolynomial.X j
  let φ_inv : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    MvPolynomial.aeval fun i => ∑ j : Fin r, (b.repr (Pi.single i 1) j) • MvPolynomial.X j
  have hφ_comp_l : ∀ p, φ_to (φ_inv p) = p := by
    intro p
    have hcomp : φ_to.comp φ_inv = AlgHom.id ℂ (MvPolynomial (Fin r) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ_inv, φ_to, MvPolynomial.aeval_X,
        map_sum, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin r,
          (∑ j : Fin r, b.repr (Pi.single i 1) j • b j k • (MvPolynomial.X k : MvPolynomial (Fin r) ℂ)) =
            ((Pi.single i (1 : ℂ) : Fin r → ℂ) k) • (MvPolynomial.X k : MvPolynomial (Fin r) ℂ) := by
        intro k
        simp only [smul_smul]
        rw [← Finset.sum_smul]
        congr 1
        have := congrFun (b.sum_repr (Pi.single i 1)) k
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      simp_rw [hinner]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_apply, hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact AlgHom.congr_fun hcomp p
  have hφ_comp_r : ∀ p, φ_inv (φ_to p) = p := by
    intro p
    have hcomp : φ_inv.comp φ_to = AlgHom.id ℂ (MvPolynomial (Fin r) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ_inv, φ_to, MvPolynomial.aeval_X,
        map_sum, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin r,
          (∑ j : Fin r, b i j • b.repr (Pi.single j 1) k • (MvPolynomial.X k : MvPolynomial (Fin r) ℂ)) =
            (if k = i then (1 : ℂ) else 0) • (MvPolynomial.X k : MvPolynomial (Fin r) ℂ) := by
        intro k
        simp only [smul_smul]
        rw [← Finset.sum_smul]
        congr 1
        have hbi : b i = ∑ j : Fin r, b i j • Pi.single j (1 : ℂ) := by
          ext l; simp [Finset.sum_apply, Pi.single_apply]
        have hrepr := congrArg (fun x => b.repr x k) hbi
        simp only [b.repr_self, Finsupp.single_apply, map_sum, map_smul, Finsupp.coe_finset_sum,
          Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrepr
        rw [← hrepr]
        by_cases hki : k = i
        · simp [hki]
        · simp [hki, Ne.symm hki]
      simp_rw [hinner]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact AlgHom.congr_fun hcomp p
  -- Conjugation: actC (φ_to (X_i)) = lam i • φ_to (X_i)
  have hactC_φX : ∀ i : Fin r, actC (φ_to (MvPolynomial.X i)) = lam i • φ_to (MvPolynomial.X i) := by
    intro i
    simp only [φ_to, actC, MvPolynomial.aeval_X, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    simp only [smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    have h1 := congrFun (hb_eig i) k
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    have hbi : b i = ∑ j : Fin r, b i j • Pi.single j (1 : ℂ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hbi]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      extendMatrixC_apply_single]
  -- Conjugation on monomials: actC (φ_to (monomial d 1)) = (∏ i, (lam i)^(d i)) • φ_to (monomial d 1)
  have hactC_φmon : ∀ d : Fin r →₀ ℕ,
      actC (φ_to (MvPolynomial.monomial d 1)) =
        (∏ i : Fin r, (lam i) ^ (d i)) • φ_to (MvPolynomial.monomial d 1) := by
    intro d
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, map_prod, map_prod]
    simp only [map_pow, hactC_φX, smul_pow, Finset.prod_smul]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ d.support)]
    intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]
  -- Monomial basis of weightedHomogeneousSubmodule ℚ w n
  let bQ := weightedMonomialBasis w hw n
  -- Compute LHS trace in basis bQ: ∑_d coeff d (linearPolyAction g (monomial d 1))
  dsimp only
  rw [LinearMap.trace_eq_matrix_trace ℚ bQ, Matrix.trace, Rat.cast_sum]
  -- In fact, in ℂ, the matrix of actC on the monomial basis has the EXACT same entries (cast to ℂ)!
  let MC : Matrix (weightedMonomials w hw n) (weightedMonomials w hw n) ℂ :=
    Matrix.of fun d1 d2 => MvPolynomial.coeff d1.1 (actC (MvPolynomial.monomial d2.1 1))
  let PC : Matrix (weightedMonomials w hw n) (weightedMonomials w hw n) ℂ :=
    Matrix.of fun d1 d2 => MvPolynomial.coeff d1.1 (φ_to (MvPolynomial.monomial d2.1 1))
  let QC : Matrix (weightedMonomials w hw n) (weightedMonomials w hw n) ℂ :=
    Matrix.of fun d1 d2 => MvPolynomial.coeff d1.1 (φ_inv (MvPolynomial.monomial d2.1 1))
  -- First: LHS diagonal entry = MC d d
  have hdiag : ∀ d : weightedMonomials w hw n,
      (LinearMap.toMatrix bQ bQ ((linearPolyAction g).toLinearMap.restrict (linearPolyAction_preserves_hom w g gw n)) d d : ℂ) = MC d d := by
    intro d
    rw [LinearMap.toMatrix_apply]
    have hcoeff : ∀ p : MvPolynomial.weightedHomogeneousSubmodule ℚ w n,
        bQ.repr p d = MvPolynomial.coeff d.1 (p : MvPolynomial (Fin r) ℚ) := by
      intro p
      have h1 := congrArg (fun x : MvPolynomial.weightedHomogeneousSubmodule ℚ w n =>
        MvPolynomial.coeff d.1 (x : MvPolynomial (Fin r) ℚ)) (bQ.sum_repr p)
      simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
        bQ, weightedMonomialBasis, Module.Basis.coe_mk, MvPolynomial.coeff_monomial, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at h1
      rw [Finset.sum_eq_single d] at h1
      · simpa [bQ, weightedMonomialBasis] using h1
      · intro j _ hjd; simp [show j.1 ≠ d.1 from fun h => hjd (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoeff]
    simp only [LinearMap.restrict_apply, AlgHom.toLinearMap_apply, bQ, weightedMonomialBasis,
      Module.Basis.coe_mk, MC, Matrix.of_apply]
    -- Show MvPolynomial.map (algebraMap ℚ ℂ) (linearPolyAction g p) = actC (MvPolynomial.map (algebraMap ℚ ℂ) p)
    have hmap : MvPolynomial.map (algebraMap ℚ ℂ) (linearPolyAction g (MvPolynomial.monomial d.1 1)) =
        actC (MvPolynomial.monomial d.1 1) := by
      have h1 : (MvPolynomial.mapAlgHom (Algebra.ofId ℚ ℂ)).comp (linearPolyAction g) =
          (actC.restrictScalars ℚ).comp (MvPolynomial.mapAlgHom (Algebra.ofId ℚ ℂ)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [linearPolyAction, actC, MvPolynomial.aeval_X, map_sum, map_smul, Algebra.smul_def]
      have h2 := AlgHom.congr_fun h1 (MvPolynomial.monomial d.1 1)
      simpa [MvPolynomial.map_monomial] using h2
    have := congrArg (MvPolynomial.coeff d.1) hmap
    simpa [MvPolynomial.coeff_map] using this
  -- Next: φ_to and φ_inv preserve weighted homogeneity of degree n!
  have hφ_to_hom : ∀ d : weightedMonomials w hw n,
      MvPolynomial.IsWeightedHomogeneous w (φ_to (MvPolynomial.monomial d.1 1)) n := by
    intro d
    have hX : ∀ i : Fin r, MvPolynomial.IsWeightedHomogeneous w
        (∑ j : Fin r, (b i j) • (MvPolynomial.X j : MvPolynomial (Fin r) ℂ)) (w i) := by
      intro i
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro j _
      by_cases hj : w j = w i
      · rw [← hj]; exact isWeightedHomogeneous_smul w _ (MvPolynomial.isWeightedHomogeneous_X ℂ w j)
      · rw [hb_w i j hj, zero_smul]; exact MvPolynomial.isWeightedHomogeneous_zero ℂ w (w i)
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
    have hhd : Finsupp.weight w d.1 = n := (mem_weightedMonomials w hw n d.1).mp d.2
    have hthis : ∀ s : Finset (Fin r), MvPolynomial.IsWeightedHomogeneous w
        (∏ i ∈ s, φ_to (MvPolynomial.X i ^ d.1 i)) (∑ i ∈ s, d.1 i * w i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.isWeightedHomogeneous_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow]
        have ha1 : MvPolynomial.IsWeightedHomogeneous w (φ_to (MvPolynomial.X a) ^ d.1 a) (d.1 a * w a) := by
          simpa [φ_to, MvPolynomial.aeval_X, smul_eq_mul] using (hX a).pow (d.1 a)
        simpa [add_comm] using ha1.mul ih
    have hres := hthis d.1.support
    have hsum : (∑ i ∈ d.1.support, d.1 i * w i) = n := by
      have h1 : Finsupp.weight w d.1 = ∑ i ∈ d.1.support, d.1 i * w i := Finsupp.weight_apply w d.1
      exact h1.symm.trans hhd
    rwa [hsum] at hres
  have hφ_inv_hom : ∀ d : weightedMonomials w hw n,
      MvPolynomial.IsWeightedHomogeneous w (φ_inv (MvPolynomial.monomial d.1 1)) n := by
    intro d
    -- First show b.repr (Pi.single i 1) j = 0 when w j ≠ w i
    have hbrepr_w : ∀ i j : Fin r, w j ≠ w i → b.repr (Pi.single i 1) j = 0 := by
      intro i j hj
      -- Write Pi.single i 1 = ∑ k, c_k b k; take weight-(w i) part
      -- Since b is linear independent and each b k has pure weight w k, the components with w k ≠ w i vanish!
      have hsum : (∑ k : Fin r, b.repr (Pi.single i 1) k • b k) = Pi.single i 1 := b.sum_repr _
      have hsplit : (∑ k : Fin r, (if w k = w i then (0 : ℂ) else b.repr (Pi.single i 1) k) • b k) = 0 := by
        ext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hl : w l = w i
        · apply Finset.sum_eq_zero
          intro k _
          by_cases hk : w k = w i
          · simp [hk]
          · rw [if_neg hk, hb_w k l (by omega), mul_zero]
        · have h1 := congrFun hsum l
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
          have hli : l ≠ i := fun h => hl (by rw [h])
          rw [if_neg hli] at h1
          trans (∑ k : Fin r, b.repr (Pi.single i 1) k * b k l)
          · apply Finset.sum_congr rfl; intro k _
            by_cases hk : w k = w i
            · rw [if_pos hk, zero_mul, hb_w k l (by omega), mul_zero]
            · rw [if_neg hk]
          · exact h1
      have hli := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hsplit j
      simpa [hj] using hli
    have hX : ∀ i : Fin r, MvPolynomial.IsWeightedHomogeneous w
        (∑ j : Fin r, (b.repr (Pi.single i 1) j) • (MvPolynomial.X j : MvPolynomial (Fin r) ℂ)) (w i) := by
      intro i
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro j _
      by_cases hj : w j = w i
      · rw [← hj]; exact isWeightedHomogeneous_smul w _ (MvPolynomial.isWeightedHomogeneous_X ℂ w j)
      · rw [hbrepr_w i j hj, zero_smul]; exact MvPolynomial.isWeightedHomogeneous_zero ℂ w (w i)
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
    have hhd : Finsupp.weight w d.1 = n := (mem_weightedMonomials w hw n d.1).mp d.2
    have hthis : ∀ s : Finset (Fin r), MvPolynomial.IsWeightedHomogeneous w
        (∏ i ∈ s, φ_inv (MvPolynomial.X i ^ d.1 i)) (∑ i ∈ s, d.1 i * w i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.isWeightedHomogeneous_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow]
        have ha1 : MvPolynomial.IsWeightedHomogeneous w (φ_inv (MvPolynomial.X a) ^ d.1 a) (d.1 a * w a) := by
          simpa [φ_inv, MvPolynomial.aeval_X, smul_eq_mul] using (hX a).pow (d.1 a)
        simpa [add_comm] using ha1.mul ih
    have hres := hthis d.1.support
    have hsum : (∑ i ∈ d.1.support, d.1 i * w i) = n := by
      have h1 : Finsupp.weight w d.1 = ∑ i ∈ d.1.support, d.1 i * w i := Finsupp.weight_apply w d.1
      exact h1.symm.trans hhd
    rwa [hsum] at hres
  -- Matrix identities: PC * QC = 1 and MC * PC = PC * diag(∏_i λ_i^{d_i})!
  have hPQ : PC * QC = 1 := by
    ext d1 d2
    simp only [Matrix.mul_apply, PC, QC, Matrix.of_apply, Matrix.one_apply]
    have h1 := congrArg (MvPolynomial.coeff d1.1) (hφ_comp_l (MvPolynomial.monomial d2.1 1))
    rw [MvPolynomial.coeff_monomial] at h1
    have h2 : φ_inv (MvPolynomial.monomial d2.1 1) =
        ∑ d : weightedMonomials w hw n,
          MvPolynomial.coeff d.1 (φ_inv (MvPolynomial.monomial d2.1 1)) • MvPolynomial.monomial d.1 1 := by
      have hp := hφ_inv_hom d2
      have hsub : (φ_inv (MvPolynomial.monomial d2.1 1)).support ⊆ weightedMonomials w hw n :=
        fun d hd => (mem_weightedMonomials w hw n d).mpr (hp (MvPolynomial.mem_support_iff.mp hd))
      conv_lhs => rw [(φ_inv (MvPolynomial.monomial d2.1 1)).as_sum]
      symm
      rw [Finset.sum_coe_sort (weightedMonomials w hw n)
        (fun d => MvPolynomial.coeff d (φ_inv (MvPolynomial.monomial d2.1 1)) • MvPolynomial.monomial d (1 : ℂ))]
      rw [← Finset.sum_subset hsub (fun d _ hd => by simp [MvPolynomial.notMem_support_iff.mp hd])]
      congr 1; ext d; rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h2, map_sum, MvPolynomial.coeff_sum] at h1
    simp only [map_smul, MvPolynomial.coeff_smul, smul_eq_mul] at h1
    have hcomm : (∑ j : weightedMonomials w hw n,
        MvPolynomial.coeff d1.1 (φ_to (MvPolynomial.monomial j.1 1)) *
        MvPolynomial.coeff j.1 (φ_inv (MvPolynomial.monomial d2.1 1))) =
        ∑ x : weightedMonomials w hw n,
        MvPolynomial.coeff x.1 (φ_inv (MvPolynomial.monomial d2.1 1)) *
        MvPolynomial.coeff d1.1 (φ_to (MvPolynomial.monomial x.1 1)) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hcomm, h1]
    have hiff : (d2.1 = d1.1) ↔ (d1 = d2) := ⟨fun h => Subtype.ext h.symm, fun h => congrArg Subtype.val h.symm⟩
    by_cases h : d1 = d2
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
  have hMP : MC * PC = PC * Matrix.diagonal (fun d : weightedMonomials w hw n => ∏ i : Fin r, (lam i) ^ (d.1 i)) := by
    ext d1 d2
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, MC, PC, Matrix.of_apply]
    have h1 := congrArg (MvPolynomial.coeff d1.1) (hactC_φmon d2.1)
    simp only [MvPolynomial.coeff_smul, smul_eq_mul] at h1
    have h2 : φ_to (MvPolynomial.monomial d2.1 1) =
        ∑ d : weightedMonomials w hw n,
          MvPolynomial.coeff d.1 (φ_to (MvPolynomial.monomial d2.1 1)) • MvPolynomial.monomial d.1 1 := by
      have hp := hφ_to_hom d2
      have hsub : (φ_to (MvPolynomial.monomial d2.1 1)).support ⊆ weightedMonomials w hw n :=
        fun d hd => (mem_weightedMonomials w hw n d).mpr (hp (MvPolynomial.mem_support_iff.mp hd))
      conv_lhs => rw [(φ_to (MvPolynomial.monomial d2.1 1)).as_sum]
      symm
      rw [Finset.sum_coe_sort (weightedMonomials w hw n)
        (fun d => MvPolynomial.coeff d (φ_to (MvPolynomial.monomial d2.1 1)) • MvPolynomial.monomial d (1 : ℂ))]
      rw [← Finset.sum_subset hsub (fun d _ hd => by simp [MvPolynomial.notMem_support_iff.mp hd])]
      congr 1; ext d; rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    conv_lhs at h1 => rw [h2, map_sum, MvPolynomial.coeff_sum]
    simp only [map_smul, MvPolynomial.coeff_smul, smul_eq_mul] at h1
    rw [mul_comm (MvPolynomial.coeff d1.1 (φ_to (MvPolynomial.monomial d2.1 1))), ← h1]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  -- Now trace(MC) = trace(MC * PC * QC) = trace(PC * D * QC) = trace(QC * PC * D) = trace(D)!
  -- Actually even simpler: trace(MC) = trace(MC * (PC * QC)) = trace((MC * PC) * QC) = trace((PC * D) * QC)
  -- = trace(D * (QC * PC))? We need QC * PC = 1, which follows from PC * QC = 1 (finite square matrix)!
  have hQP : QC * PC = 1 := by
    ext d1 d2
    simp only [Matrix.mul_apply, QC, PC, Matrix.of_apply, Matrix.one_apply]
    have h1 := congrArg (MvPolynomial.coeff d1.1) (hφ_comp_r (MvPolynomial.monomial d2.1 1))
    rw [MvPolynomial.coeff_monomial] at h1
    have h2 : φ_to (MvPolynomial.monomial d2.1 1) =
        ∑ d : weightedMonomials w hw n,
          MvPolynomial.coeff d.1 (φ_to (MvPolynomial.monomial d2.1 1)) • MvPolynomial.monomial d.1 1 := by
      have hp := hφ_to_hom d2
      have hsub : (φ_to (MvPolynomial.monomial d2.1 1)).support ⊆ weightedMonomials w hw n :=
        fun d hd => (mem_weightedMonomials w hw n d).mpr (hp (MvPolynomial.mem_support_iff.mp hd))
      conv_lhs => rw [(φ_to (MvPolynomial.monomial d2.1 1)).as_sum]
      symm
      rw [Finset.sum_coe_sort (weightedMonomials w hw n)
        (fun d => MvPolynomial.coeff d (φ_to (MvPolynomial.monomial d2.1 1)) • MvPolynomial.monomial d 1)]
      rw [← Finset.sum_subset hsub (fun d _ hd => by simp [MvPolynomial.notMem_support_iff.mp hd])]
      congr 1; ext d; rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h2, map_sum, MvPolynomial.coeff_sum] at h1
    simp only [map_smul, MvPolynomial.coeff_smul, smul_eq_mul] at h1
    have hcomm : (∑ j : weightedMonomials w hw n,
        MvPolynomial.coeff d1.1 (φ_inv (MvPolynomial.monomial j.1 1)) *
        MvPolynomial.coeff j.1 (φ_to (MvPolynomial.monomial d2.1 1))) =
        ∑ x : weightedMonomials w hw n,
        MvPolynomial.coeff x.1 (φ_to (MvPolynomial.monomial d2.1 1)) *
        MvPolynomial.coeff d1.1 (φ_inv (MvPolynomial.monomial x.1 1)) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hcomm, h1]
    have hiff : (d2.1 = d1.1) ↔ (d1 = d2) := ⟨fun h => Subtype.ext h.symm, fun h => congrArg Subtype.val h.symm⟩
    by_cases h : d1 = d2
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
  have htr : Matrix.trace MC = ∑ d : weightedMonomials w hw n, ∏ i : Fin r, (lam i) ^ (d.1 i) := by
    let D := Matrix.diagonal (fun d : weightedMonomials w hw n => ∏ i : Fin r, (lam i) ^ (d.1 i))
    calc Matrix.trace MC = Matrix.trace (MC * 1) := by rw [Matrix.mul_one]
      _ = Matrix.trace (MC * (PC * QC)) := by rw [hPQ]
      _ = Matrix.trace ((MC * PC) * QC) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((PC * D) * QC) := by rw [hMP]
      _ = Matrix.trace (QC * (PC * D)) := Matrix.trace_mul_comm (PC * D) QC
      _ = Matrix.trace ((QC * PC) * D) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (1 * D) := by rw [hQP]
      _ = Matrix.trace D := by rw [Matrix.one_mul]
      _ = ∑ d : weightedMonomials w hw n, ∏ i : Fin r, (lam i) ^ (d.1 i) := by
        simp [Matrix.trace, D]
  calc ∑ d : weightedMonomials w hw n,
        ((LinearMap.toMatrix bQ bQ ((linearPolyAction g).toLinearMap.restrict (linearPolyAction_preserves_hom w g gw n))).diag d : ℂ)
      = ∑ d : weightedMonomials w hw n, MC d d :=
        Finset.sum_congr rfl (fun d _ => by rw [Matrix.diag_apply]; exact hdiag d)
    _ = Matrix.trace MC := rfl
    _ = ∑ d : weightedMonomials w hw n, ∏ i : Fin r, (lam i) ^ (d.1 i) := htr
    _ = ∑ d ∈ weightedMonomials w hw n, ∏ i : Fin r, (lam i) ^ (d i) :=
      Finset.sum_attach (weightedMonomials w hw n) (fun d => ∏ i : Fin r, (lam i) ^ (d i))

private lemma part2 (r : ℕ) (w : Fin r → ℕ) (hw : ∀ i : Fin r, 0 < w i)
    (G : Type*) [Group G] [Fintype G]
    (ρ : G →* ((Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)))
    (hρw : ∀ (g : G) (i j : Fin r), w j ≠ w i → ρ g (Pi.single i 1) j = 0) :
    IsRationalSeries (poincareSeries (invariantHomog w ρ)) := by
  let m : ℕ := Fintype.card G
  have hm : 0 < m := Fintype.card_pos
  -- Common denominator Q = ∏ i, (1 - X^(m * w i)) ∈ ℚ[X]
  let Q : Polynomial ℚ := ∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ (m * w i))
  have hQne : Q ≠ 0 := poly_prod_ne_zero (fun i => m * w i) (fun i => Nat.mul_pos hm (hw i))
  -- Show that (Q : PowerSeries ℚ) * poincareSeries (invariantHomog w ρ) has coeff n = 0 for all n ≥ N
  let N : ℕ := ∑ i : Fin r, m * w i + 1
  -- For each g ∈ G, get eigenvalues lam_g
  have htrace_g : ∀ g : G, ∃ lam : Fin r → ℂ, (∀ i, (lam i) ^ m = 1) ∧
      ∀ n : ℕ, (LinearMap.trace ℚ (MvPolynomial.weightedHomogeneousSubmodule ℚ w n)
        ((linearPolyAction (ρ g)).toLinearMap.restrict (linearPolyAction_preserves_hom w (ρ g) (hρw g) n)) : ℂ) =
        ∑ d ∈ weightedMonomials w hw n, ∏ i : Fin r, (lam i) ^ (d i) := by
    intro g
    have hgm : (ρ g) ^ m = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    exact trace_linearPolyAction_eq w hw (ρ g) (hρw g) m hm hgm
  choose lam hlam_pow hlam_tr using htrace_g
  -- For each g ∈ G, in ℂ⟦X⟧, (Q_ℂ) * weightedGenSeries w hw (lam g) = P_g (a polynomial of deg < N)!
  have hQ_vanish : ∀ n : ℕ, N ≤ n →
      PowerSeries.coeff n ((Q : PowerSeries ℚ) * poincareSeries (invariantHomog w ρ)) = 0 := by
    intro n hn
    -- Cast to ℂ and use injectivity of Rat.cast : ℚ → ℂ
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_zero]
    -- Express coeff n of (Q * poincareSeries) as (1/m) ∑_g coeff n (Q_ℂ * weightedGenSeries (lam g))
    let QC : PowerSeries ℂ := ∏ i : Fin r, (1 - PowerSeries.X ^ (m * w i))
    have hQC_coeff : ∀ k : ℕ, ((PowerSeries.coeff k (Q : PowerSeries ℚ) : ℚ) : ℂ) = PowerSeries.coeff k QC := by
      intro k
      have hmap : PowerSeries.map (algebraMap ℚ ℂ) (Q : PowerSeries ℚ) = QC := by
        change PowerSeries.map (algebraMap ℚ ℂ)
          (Polynomial.coeToPowerSeries.ringHom (∏ i : Fin r, (1 - (Polynomial.X : Polynomial ℚ) ^ (m * w i)))) = QC
        simp [QC, map_prod, map_sub, map_one, map_pow, Polynomial.coe_X]
      have := congrArg (PowerSeries.coeff k) hmap
      simpa [PowerSeries.coeff_map] using this
    have hS_coeff : ∀ k : ℕ,
        ((PowerSeries.coeff k (poincareSeries (invariantHomog w ρ)) : ℚ) : ℂ) =
          ((m : ℂ)⁻¹) * ∑ g : G, PowerSeries.coeff k (weightedGenSeries w hw (lam g)) := by
      intro k
      simp only [poincareSeries, PowerSeries.coeff_mk]
      -- Use Reynolds formula on V = weightedHomogeneousSubmodule ℚ w k
      have hfin : Module.Finite ℚ (MvPolynomial.weightedHomogeneousSubmodule ℚ w k) :=
        Module.Finite.of_basis (weightedMonomialBasis w hw k)
      let ρ_k : G →* (MvPolynomial.weightedHomogeneousSubmodule ℚ w k →ₗ[ℚ]
          MvPolynomial.weightedHomogeneousSubmodule ℚ w k) :=
        { toFun := fun g => (linearPolyAction (ρ g)).toLinearMap.restrict
            (linearPolyAction_preserves_hom w (ρ g) (hρw g) k)
          map_one' := by
            apply LinearMap.ext; rintro ⟨p, hp⟩; apply Subtype.ext
            simp only [LinearMap.restrict_apply, AlgHom.toLinearMap_apply, map_one, Module.End.one_apply]
            have h1 : linearPolyAction (1 : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ)) = AlgHom.id ℚ _ := by
              apply MvPolynomial.algHom_ext; intro i
              simp only [linearPolyAction, MvPolynomial.aeval_X, AlgHom.id_apply, LinearEquiv.coe_one, id_eq]
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro h; exact absurd (Finset.mem_univ _) h
            exact AlgHom.congr_fun h1 p
          map_mul' := fun g1 g2 => by
            apply LinearMap.ext; rintro ⟨p, hp⟩; apply Subtype.ext
            simp only [LinearMap.restrict_apply, AlgHom.toLinearMap_apply, map_mul, Module.End.mul_apply]
            have h1 : linearPolyAction (ρ g1 * ρ g2) =
                (linearPolyAction (ρ g1)).comp (linearPolyAction (ρ g2)) := by
              apply MvPolynomial.algHom_ext; intro i
              simp only [linearPolyAction, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_smul,
                Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              congr 1; ext l
              rw [← Finset.sum_smul]
              congr 1
              have h2 : ρ g2 (Pi.single i 1) = ∑ j : Fin r, (ρ g2 (Pi.single i 1) j) • Pi.single j (1 : ℚ) := by
                ext j; simp [Finset.sum_apply, Pi.single_apply]
              have h3 : (ρ g1 * ρ g2) (Pi.single i 1) = ρ g1 (ρ g2 (Pi.single i 1)) := rfl
              rw [h3, h2, map_sum]
              simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            exact AlgHom.congr_fun h1 p }
      -- Identify invariantHomog w ρ k with ⨅ g, ker (ρ_k g - id) via linear equiv
      let e_inv : invariantHomog w ρ k ≃ₗ[ℚ]
          (⨅ g : G, LinearMap.ker (ρ_k g - LinearMap.id) :
            Submodule ℚ (MvPolynomial.weightedHomogeneousSubmodule ℚ w k)) :=
        { toFun := fun x => ⟨⟨x.1, x.2.1⟩, by
            have hp2 := x.2.2
            rw [SetLike.mem_coe, Submodule.mem_iInf] at hp2
            rw [Submodule.mem_iInf]
            intro g
            have hg := hp2 g
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hg ⊢
            apply Subtype.ext
            exact hg⟩
          invFun := fun y => ⟨y.1.1, y.1.2, by
            have hp2 := y.2
            rw [Submodule.mem_iInf] at hp2
            rw [SetLike.mem_coe, Submodule.mem_iInf]
            intro g
            have hg := hp2 g
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hg ⊢
            exact congrArg Subtype.val hg⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [LinearEquiv.finrank_eq e_inv, Rat.cast_natCast]
      have hrey := finrank_fixed_eq_avg_trace ρ_k
      have hreyC := congrArg (Rat.cast (K := ℂ)) hrey
      simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum] at hreyC
      rw [hreyC]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      simpa [ρ_k, weightedGenSeries, PowerSeries.coeff_mk] using hlam_tr g k
    rw [PowerSeries.coeff_mul, Rat.cast_sum]
    simp_rw [Rat.cast_mul, hQC_coeff, hS_coeff, mul_left_comm _ ((m : ℂ)⁻¹), Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Show each inner sum = coeff n (QC * weightedGenSeries w hw (lam g)) = 0!
    have hzero : ∀ g : G,
        (∑ x ∈ Finset.antidiagonal n, PowerSeries.coeff x.1 QC *
          PowerSeries.coeff x.2 (weightedGenSeries w hw (lam g))) = 0 := by
      intro g
      rw [← PowerSeries.coeff_mul]
      -- Factor QC = (∏_i (∑_{k < m} (lam g i)^k X^{k * w i})) * (∏_i (1 - lam g i * X^{w i}))
      let Pg : Polynomial ℂ := ∏ i : Fin r, ∑ k ∈ Finset.range m,
        Polynomial.C ((lam g i) ^ k) * (Polynomial.X : Polynomial ℂ) ^ (k * w i)
      have hPg_mul : QC * weightedGenSeries w hw (lam g) = (Pg : PowerSeries ℂ) := by
        have hfac : QC = (Pg : PowerSeries ℂ) *
            ∏ i : Fin r, (1 - PowerSeries.C (lam g i) * PowerSeries.X ^ w i) := by
          change QC = Polynomial.coeToPowerSeries.ringHom Pg *
              ∏ i : Fin r, (1 - PowerSeries.C (lam g i) * PowerSeries.X ^ w i)
          simp only [QC, Pg, map_prod, map_sum, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
            Polynomial.coe_C, Polynomial.coe_X, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro i _
          have hterm : ∀ k : ℕ, PowerSeries.C (lam g i) ^ k * (PowerSeries.X : PowerSeries ℂ) ^ (k * w i) =
              (PowerSeries.C (lam g i) * PowerSeries.X ^ w i) ^ k := fun k => by
            rw [mul_pow, ← pow_mul, mul_comm (w i) k]
          rw [Finset.sum_congr rfl (fun k _ => hterm k)]
          rw [geom_sum_mul_neg, mul_pow, ← map_pow, hlam_pow g i, map_one, one_mul,
            ← pow_mul, mul_comm (w i) m]
        rw [hfac, mul_assoc, weighted_prod_mul_genSeries r w hw (lam g), mul_one]
      rw [hPg_mul, Polynomial.coeff_coe]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg : Pg.natDegree ≤ ∑ i : Fin r, m * w i := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        apply Finset.sum_le_sum
        intro i _
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk =>
          le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _)
            (Nat.mul_le_mul_right (w i) (le_of_lt (Finset.mem_range.mp hk))))
      omega
    simp_rw [← Finset.mul_sum, hzero]; simp
  -- Construct P = ∑_{k < N} coeff k (Q * S) X^k
  let P : Polynomial ℚ := ∑ k ∈ Finset.range N,
    Polynomial.C (PowerSeries.coeff k ((Q : PowerSeries ℚ) * poincareSeries (invariantHomog w ρ))) *
      (Polynomial.X : Polynomial ℚ) ^ k
  refine ⟨P, Q, hQne, ?_⟩
  ext n
  rw [Polynomial.coeff_coe]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [Ne.symm hkn]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  · rw [hQ_vanish n (Nat.le_of_not_lt hn)]
    symm; apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have : n ≠ k := by omega
    simp [this]

end OMA.S_mo_427812

theorem OMA.solution : type_of% @OMA.S_mo_427812.main :=
  ⟨OMA.S_mo_427812.part1, OMA.S_mo_427812.part2⟩
