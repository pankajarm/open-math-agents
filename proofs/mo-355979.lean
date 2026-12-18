import OMAStatements.S_mo_355979
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace OMA_mo_355979

open OMA.S_mo_355979 MvPolynomial

-- Helper: aeval of weighted-homogeneous polynomials preserves weighted homogeneity
private lemma isWeightedHomogeneous_aeval {K : Type*} [Field K] {n m : ℕ}
    (a : Fin n → ℕ) (b : Fin m → ℕ) (g : Fin n → MvPolynomial (Fin m) K)
    (hg : ∀ i : Fin n, IsWeightedHomogeneous b (g i) (a i))
    {d : ℕ} {f : MvPolynomial (Fin n) K} (hf : IsWeightedHomogeneous a f d) :
    IsWeightedHomogeneous b (aeval g f) d := by
  rw [f.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro e he
  have hwt : Finsupp.weight a e = d := hf (mem_support_iff.mp he)
  rw [monomial_eq, map_mul, aeval_C, map_finsuppProd]
  have hprod : IsWeightedHomogeneous b (e.prod fun i k => (aeval g (X i : MvPolynomial (Fin n) K)) ^ k) (Finsupp.weight a e) := by
    simp only [aeval_X, Finsupp.weight_apply]
    rw [Finsupp.prod, Finsupp.sum]
    clear hwt hf he
    induction e.support using Finset.induction with
    | empty =>
      simp [isWeightedHomogeneous_one]
    | insert i s his ih =>
      rw [Finset.prod_insert his, Finset.sum_insert his]
      have h1 : IsWeightedHomogeneous b (g i ^ e i) (e i • a i) := by
        simpa [smul_eq_mul, mul_comm] using (hg i).pow (e i)
      exact h1.mul ih
  rw [← hwt]
  simpa [Algebra.smul_def] using hprod.C_mul (coeff e f)

-- Helper: graded AlgEquiv preserves the ideal of polynomials with zero constant term
private lemma eval_zero_of_isWeightedHomogeneous {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) {d : ℕ} (hd : 0 < d)
    {f : MvPolynomial (Fin n) K} (hf : IsWeightedHomogeneous a f d) :
    eval (0 : Fin n → K) f = 0 := by
  rw [f.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro e he
  have hwt : Finsupp.weight a e = d := hf (mem_support_iff.mp he)
  have hne : e ≠ 0 := by
    intro h0; rw [h0, map_zero] at hwt; omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi0 : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
  rw [eval_monomial, Finsupp.prod]
  simp only [Pi.zero_apply]
  have hprod0 : (∏ j ∈ e.support, (0 : K) ^ e j) = 0 :=
    Finset.prod_eq_zero hi (zero_pow hi0)
  rw [hprod0, mul_zero]

private lemma eval_zero_map_graded {K : Type*} [Field K] {n m : ℕ}
    (a : Fin n → ℕ) (b : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (Φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K)
    (hΦ : ∀ d f, IsWeightedHomogeneous a f d → IsWeightedHomogeneous b (Φ f) d)
    (f : MvPolynomial (Fin n) K) :
    eval (0 : Fin m → K) (Φ f) = eval (0 : Fin n → K) f := by
  rw [f.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases he : e = 0
  · subst he
    simp [monomial_zero']
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr he
    have hi0 : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hpos : 0 < Finsupp.weight a e := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      have hterm : 0 < e i * a i := Nat.mul_pos hi0 (ha i)
      have hle : e i * a i ≤ ∑ j ∈ e.support, e j • a j :=
        Finset.single_le_sum (f := fun j => e j • a j) (fun _ _ => Nat.zero_le _) hi
      omega
    have hhom : IsWeightedHomogeneous a (monomial e (coeff e f)) (Finsupp.weight a e) :=
      isWeightedHomogeneous_monomial a e (coeff e f) rfl
    rw [eval_zero_of_isWeightedHomogeneous hb hpos (hΦ _ _ hhom),
        eval_zero_of_isWeightedHomogeneous ha hpos hhom]

-- Ideal of polynomials with zero constant term
private noncomputable def augIdeal (K : Type*) [Field K] (n : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  RingHom.ker (eval (0 : Fin n → K))

private lemma mem_augIdeal_sq_iff {K : Type*} [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K) :
    f ∈ augIdeal K n ^ 2 ↔
      coeff 0 f = 0 ∧ ∀ i : Fin n, coeff (Finsupp.single i 1) f = 0 := by
  constructor
  · intro hf
    have hsub : augIdeal K n ^ 2 ≤
        { carrier := {p | coeff 0 p = 0 ∧ ∀ i : Fin n, coeff (Finsupp.single i 1) p = 0}
          add_mem' := fun {p q} hp hq => ⟨by simp [hp.1, hq.1], fun i => by simp [hp.2 i, hq.2 i]⟩
          zero_mem' := ⟨by simp, fun _ => by simp⟩
          smul_mem' := fun r {p} hp => by
            constructor
            · rw [smul_eq_mul, ← constantCoeff_eq, map_mul, constantCoeff_eq, hp.1, mul_zero]
            · intro i
              rw [smul_eq_mul, coeff_mul]
              apply Finset.sum_eq_zero
              intro ⟨e1, e2⟩ he
              rw [Finset.mem_antidiagonal] at he
              by_cases he2 : e2 = 0
              · dsimp only; rw [he2, hp.1, mul_zero]
              · have he2' : e2 = Finsupp.single i 1 := by
                  ext j
                  have hj := Finsupp.ext_iff.mp he j
                  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hj ⊢
                  by_cases hji : j = i
                  · subst hji; simp only [↓reduceIte] at hj ⊢
                    by_cases h0 : e2 j = 0
                    · exfalso; apply he2; ext k
                      have hk := Finsupp.ext_iff.mp he k
                      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply] at hk ⊢
                      by_cases hkj : k = j
                      · subst hkj; exact h0
                      · simp only [Ne.symm hkj, ↓reduceIte] at hk; omega
                    · omega
                  · simp only [Ne.symm hji, ↓reduceIte] at hj ⊢; omega
                dsimp only; rw [he2', hp.2 i, mul_zero] } := by
      rw [sq, Ideal.mul_le]
      intro p hp q hq
      change eval (0 : Fin n → K) p = 0 at hp
      change eval (0 : Fin n → K) q = 0 at hq
      rw [eval_zero, constantCoeff_eq] at hp hq
      constructor
      · rw [← constantCoeff_eq, map_mul, constantCoeff_eq, hp, zero_mul]
      · intro i
        rw [coeff_mul]
        apply Finset.sum_eq_zero
        intro ⟨e1, e2⟩ he
        rw [Finset.mem_antidiagonal] at he
        by_cases he1 : e1 = 0
        · dsimp only; rw [he1, hp, zero_mul]
        · have he2 : e2 = 0 := by
            ext j
            have hj := Finsupp.ext_iff.mp he j
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply] at hj ⊢
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte] at hj
              by_cases h0 : e1 j = 0
              · exfalso; apply he1; ext k
                have hk := Finsupp.ext_iff.mp he k
                simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply] at hk ⊢
                by_cases hkj : k = j
                · subst hkj; exact h0
                · simp only [Ne.symm hkj, ↓reduceIte] at hk; omega
              · omega
            · simp only [Ne.symm hji, ↓reduceIte] at hj; omega
          dsimp only; rw [he2, hq, mul_zero]
    exact hsub hf
  · rintro ⟨h0, h1⟩
    rw [f.as_sum]
    apply Ideal.sum_mem
    intro e he
    have he0 : e ≠ 0 := by
      intro h; subst h; exact (mem_support_iff.mp he) h0
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr he0
    have hi_pos : 1 ≤ e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let e' := e - Finsupp.single i 1
    have he_eq : e = Finsupp.single i 1 + e' := by
      ext j
      simp only [e', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with hji
      · subst hji; omega
      · omega
    have he'0 : e' ≠ 0 := by
      intro h
      rw [h, add_zero] at he_eq
      rw [he_eq] at he
      exact (mem_support_iff.mp he) (h1 i)
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr he'0
    have hj_pos : 1 ≤ e' j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    let e'' := e' - Finsupp.single j 1
    have he'_eq : e' = Finsupp.single j 1 + e'' := by
      ext k
      simp only [e'', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with hkj
      · subst hkj; omega
      · omega
    have hmon : monomial e (coeff e f) = X i * (X j * monomial e'' (coeff e f)) := by
      rw [he_eq, he'_eq]
      simp only [X, monomial_mul, one_mul]
    rw [hmon, sq]
    have hXi : (X i : MvPolynomial (Fin n) K) ∈ augIdeal K n := by
      change eval (0 : Fin n → K) (X i) = 0; simp
    have hXj : (X j : MvPolynomial (Fin n) K) ∈ augIdeal K n := by
      change eval (0 : Fin n → K) (X j) = 0; simp
    exact Ideal.mul_mem_mul hXi (Ideal.mul_mem_right _ _ hXj)

-- Dimension of the degree-d indecomposables equals the number of variables of weight d
private lemma card_weight_eq_of_graded_equiv {K : Type*} [Field K] {n m : ℕ}
    (a : Fin n → ℕ) (b : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (Φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin m) K)
    (hΦ : ∀ d f, IsWeightedHomogeneous a f d → IsWeightedHomogeneous b (Φ f) d)
    (hΦsymm : ∀ d g, IsWeightedHomogeneous b g d → IsWeightedHomogeneous a (Φ.symm g) d)
    (d : ℕ) :
    (Finset.univ.filter fun i : Fin n => a i = d).card =
    (Finset.univ.filter fun j : Fin m => b j = d).card := by
  by_cases hd : d = 0
  · subst hd
    have h1 : (Finset.univ.filter fun i : Fin n => a i = 0) = ∅ := by
      ext i; simp; exact Nat.ne_of_gt (ha i)
    have h2 : (Finset.univ.filter fun j : Fin m => b j = 0) = ∅ := by
      ext j; simp; exact Nat.ne_of_gt (hb j)
    rw [h1, h2]
    rfl
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  -- Linear map from weightedHomogeneousSubmodule K a d to ({i // a i = d} → K)
  let Rd := weightedHomogeneousSubmodule K a d
  let Sd := weightedHomogeneousSubmodule K b d
  let L_a : Rd →ₗ[K] ({i : Fin n // a i = d} → K) :=
    { toFun := fun f i => coeff (Finsupp.single i.1 1) f.1
      map_add' := fun f g => by funext i; simp
      map_smul' := fun c f => by funext i; simp }
  let L_b : Sd →ₗ[K] ({j : Fin m // b j = d} → K) :=
    { toFun := fun g j => coeff (Finsupp.single j.1 1) g.1
      map_add' := fun f g => by funext j; simp
      map_smul' := fun c f => by funext j; simp }
  have hL_a_surj : Function.Surjective L_a := by
    intro v
    let p : MvPolynomial (Fin n) K := ∑ i : {i : Fin n // a i = d}, C (v i) * X i.1
    have hp : IsWeightedHomogeneous a p d := by
      apply IsWeightedHomogeneous.sum
      intro i _
      have hXi : IsWeightedHomogeneous a (X i.1 : MvPolynomial (Fin n) K) d := by
        have h := isWeightedHomogeneous_X K a i.1; rwa [i.2] at h
      exact hXi.C_mul (v i)
    refine ⟨⟨p, hp⟩, ?_⟩
    funext i
    simp only [L_a, LinearMap.coe_mk, AddHom.coe_mk, p, coeff_sum]
    rw [Finset.sum_eq_single i]
    · simp [coeff_C_mul, coeff_X]
    · intro k _ hki
      have hne : Finsupp.single k.1 1 ≠ Finsupp.single i.1 1 := by
        intro h; apply hki; apply Subtype.ext
        have := Finsupp.ext_iff.mp h i.1
        simp [Finsupp.single_apply] at this
        by_contra hne'; simp [hne'] at this
      simp [coeff_C_mul, coeff_X, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL_b_surj : Function.Surjective L_b := by
    intro v
    let p : MvPolynomial (Fin m) K := ∑ j : {j : Fin m // b j = d}, C (v j) * X j.1
    have hp : IsWeightedHomogeneous b p d := by
      apply IsWeightedHomogeneous.sum
      intro j _
      have hXj : IsWeightedHomogeneous b (X j.1 : MvPolynomial (Fin m) K) d := by
        have h := isWeightedHomogeneous_X K b j.1; rwa [j.2] at h
      exact hXj.C_mul (v j)
    refine ⟨⟨p, hp⟩, ?_⟩
    funext j
    simp only [L_b, LinearMap.coe_mk, AddHom.coe_mk, p, coeff_sum]
    rw [Finset.sum_eq_single j]
    · simp [coeff_C_mul, coeff_X]
    · intro k _ hkj
      have hne : Finsupp.single k.1 1 ≠ Finsupp.single j.1 1 := by
        intro h; apply hkj; apply Subtype.ext
        have := Finsupp.ext_iff.mp h j.1
        simp [Finsupp.single_apply] at this
        by_contra hne'; simp [hne'] at this
      simp [coeff_C_mul, coeff_X, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Kernel of L_a is exactly {f ∈ Rd | f.1 ∈ augIdeal K n ^ 2}
  have hker_a : ∀ f : Rd, f ∈ LinearMap.ker L_a ↔ f.1 ∈ augIdeal K n ^ 2 := by
    intro f
    rw [LinearMap.mem_ker, mem_augIdeal_sq_iff]
    constructor
    · intro hf
      refine ⟨?_, fun i => ?_⟩
      · rw [← constantCoeff_eq, ← eval_zero]; exact eval_zero_of_isWeightedHomogeneous ha hd_pos f.2
      · by_cases hai : a i = d
        · exact congrFun hf ⟨i, hai⟩
        · by_contra hne
          have hwt := f.2 hne
          simp [Finsupp.weight_apply, Finsupp.linearCombination_single] at hwt
          exact hai hwt
    · rintro ⟨_, h1⟩
      funext i; exact h1 i.1
  have hker_b : ∀ g : Sd, g ∈ LinearMap.ker L_b ↔ g.1 ∈ augIdeal K m ^ 2 := by
    intro g
    rw [LinearMap.mem_ker, mem_augIdeal_sq_iff]
    constructor
    · intro hg
      refine ⟨?_, fun j => ?_⟩
      · rw [← constantCoeff_eq, ← eval_zero]; exact eval_zero_of_isWeightedHomogeneous hb hd_pos g.2
      · by_cases hbj : b j = d
        · exact congrFun hg ⟨j, hbj⟩
        · by_contra hne
          have hwt := g.2 hne
          simp [Finsupp.weight_apply, Finsupp.linearCombination_single] at hwt
          exact hbj hwt
    · rintro ⟨_, h1⟩
      funext j; exact h1 j.1
  -- Φ maps augIdeal K n ^ 2 into augIdeal K m ^ 2 and vice versa
  have hΦ_aug : ∀ f, f ∈ augIdeal K n → Φ f ∈ augIdeal K m := by
    intro f hf
    change eval (0 : Fin m → K) (Φ.toAlgHom f) = 0
    rw [eval_zero_map_graded a b ha hb Φ.toAlgHom hΦ f]
    exact hf
  have hΦ_aug2 : ∀ f, f ∈ augIdeal K n ^ 2 → Φ f ∈ augIdeal K m ^ 2 := by
    intro f hf
    have hle : augIdeal K n ^ 2 ≤ Ideal.comap Φ.toRingHom (augIdeal K m ^ 2) := by
      rw [sq, Ideal.mul_le]
      intro p hp q hq
      change Φ (p * q) ∈ augIdeal K m ^ 2
      rw [map_mul, sq]
      exact Ideal.mul_mem_mul (hΦ_aug p hp) (hΦ_aug q hq)
    exact hle hf
  have hΦsymm_aug : ∀ g, g ∈ augIdeal K m → Φ.symm g ∈ augIdeal K n := by
    intro g hg
    change eval (0 : Fin n → K) (Φ.symm.toAlgHom g) = 0
    rw [eval_zero_map_graded b a hb ha Φ.symm.toAlgHom hΦsymm g]
    exact hg
  have hΦsymm_aug2 : ∀ g, g ∈ augIdeal K m ^ 2 → Φ.symm g ∈ augIdeal K n ^ 2 := by
    intro g hg
    have hle : augIdeal K m ^ 2 ≤ Ideal.comap Φ.symm.toRingHom (augIdeal K n ^ 2) := by
      rw [sq, Ideal.mul_le]
      intro p hp q hq
      change Φ.symm (p * q) ∈ augIdeal K n ^ 2
      rw [map_mul, sq]
      exact Ideal.mul_mem_mul (hΦsymm_aug p hp) (hΦsymm_aug q hq)
    exact hle hg
  -- Linear equivalence Rd ≃ₗ[K] Sd preserving kernels
  let eRS : Rd ≃ₗ[K] Sd :=
    { toFun := fun f => ⟨Φ f.1, hΦ d f.1 f.2⟩
      invFun := fun g => ⟨Φ.symm g.1, hΦsymm d g.1 g.2⟩
      left_inv := fun f => Subtype.ext (Φ.symm_apply_apply f.1)
      right_inv := fun g => Subtype.ext (Φ.apply_symm_apply g.1)
      map_add' := fun f1 f2 => Subtype.ext (map_add Φ f1.1 f2.1)
      map_smul' := fun c f => Subtype.ext (map_smul Φ c f.1) }
  let eQuot : (Rd ⧸ LinearMap.ker L_a) ≃ₗ[K] (Sd ⧸ LinearMap.ker L_b) :=
    Submodule.quotEquivOfEq _ _ (by rfl) ≪≫ₗ
    (Submodule.Quotient.equiv (LinearMap.ker L_a) (LinearMap.ker L_b) eRS (by
      ext g
      simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨f, hf, rfl⟩
        rw [← LinearMap.mem_ker, hker_b]
        exact hΦ_aug2 f.1 ((hker_a f).mp (LinearMap.mem_ker.mpr hf))
      · intro hg
        refine ⟨eRS.symm g, ?_, eRS.apply_symm_apply g⟩
        rw [← LinearMap.mem_ker, hker_a]
        exact hΦsymm_aug2 g.1 ((hker_b g).mp (LinearMap.mem_ker.mpr hg))))
  let eFin : ({i : Fin n // a i = d} → K) ≃ₗ[K] ({j : Fin m // b j = d} → K) :=
    (LinearMap.quotKerEquivOfSurjective L_a hL_a_surj).symm ≪≫ₗ
    eQuot ≪≫ₗ
    (LinearMap.quotKerEquivOfSurjective L_b hL_b_surj)
  have hfr := LinearEquiv.finrank_eq eFin
  simp only [Module.finrank_pi, Fintype.card_subtype] at hfr
  exact hfr

theorem main_proof :
    ∀ (K : Type*) [Field K] (n m : ℕ)
      (a : Fin n → ℕ) (b : Fin m → ℕ)
      (I : Ideal (MvPolynomial (Fin n) K)) (J : Ideal (MvPolynomial (Fin m) K))
      (φ : (MvPolynomial (Fin n) K ⧸ I) ≃ₐ[K] (MvPolynomial (Fin m) K ⧸ J)),
      (∀ i : Fin n, 0 < a i) →
      (∀ j : Fin m, 0 < b j) →
      (∀ f ∈ I, ∀ d : ℕ, IsWeightedHomogeneous a f d →
        (∃ i : Fin n, d ≤ a i) → f = 0) →
      (∀ g ∈ J, ∀ d : ℕ, IsWeightedHomogeneous b g d →
        (∃ j : Fin m, d ≤ b j) → g = 0) →
      IsGradedQuotientEquiv a b I J φ →
      (∀ d : ℕ,
        (Finset.univ.filter fun i : Fin n => a i = d).card =
        (Finset.univ.filter fun j : Fin m => b j = d).card) ∧
      ∃! Φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin m) K,
        (∀ d : ℕ, ∀ f : MvPolynomial (Fin n) K,
          IsWeightedHomogeneous a f d →
          IsWeightedHomogeneous b (Φ f) d) ∧
        (∀ f : MvPolynomial (Fin n) K,
          Ideal.Quotient.mkₐ K J (Φ f) = φ (Ideal.Quotient.mkₐ K I f)) ∧
        (∀ f : MvPolynomial (Fin n) K, f ∈ I ↔ Φ f ∈ J) := by
  intro K _ n m a b I J φ ha hb hI hJ hgraded
  -- Choose homogeneous lifts g_i of φ(X_i) and f_j of φ⁻¹(Y_j)
  have hg_ex : ∀ i : Fin n, ∃ g : MvPolynomial (Fin m) K,
      IsWeightedHomogeneous b g (a i) ∧
      φ (Ideal.Quotient.mkₐ K I (X i)) = Ideal.Quotient.mkₐ K J g :=
    fun i => hgraded.1 (a i) (X i) (isWeightedHomogeneous_X K a i)
  have hf_ex : ∀ j : Fin m, ∃ f : MvPolynomial (Fin n) K,
      IsWeightedHomogeneous a f (b j) ∧
      φ.symm (Ideal.Quotient.mkₐ K J (X j)) = Ideal.Quotient.mkₐ K I f :=
    fun j => hgraded.2 (b j) (X j) (isWeightedHomogeneous_X K b j)
  let g : Fin n → MvPolynomial (Fin m) K := fun i => Classical.choose (hg_ex i)
  have hg_hom : ∀ i, IsWeightedHomogeneous b (g i) (a i) := fun i => (Classical.choose_spec (hg_ex i)).1
  have hg_mk : ∀ i, φ (Ideal.Quotient.mkₐ K I (X i)) = Ideal.Quotient.mkₐ K J (g i) :=
    fun i => (Classical.choose_spec (hg_ex i)).2
  let f : Fin m → MvPolynomial (Fin n) K := fun j => Classical.choose (hf_ex j)
  have hf_hom : ∀ j, IsWeightedHomogeneous a (f j) (b j) := fun j => (Classical.choose_spec (hf_ex j)).1
  have hf_mk : ∀ j, φ.symm (Ideal.Quotient.mkₐ K J (X j)) = Ideal.Quotient.mkₐ K I (f j) :=
    fun j => (Classical.choose_spec (hf_ex j)).2
  let Φhom : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K := aeval g
  let Ψhom : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin n) K := aeval f
  have hΦ_hom : ∀ d p, IsWeightedHomogeneous a p d → IsWeightedHomogeneous b (Φhom p) d :=
    fun d p hp => isWeightedHomogeneous_aeval a b g hg_hom hp
  have hΨ_hom : ∀ d q, IsWeightedHomogeneous b q d → IsWeightedHomogeneous a (Ψhom q) d :=
    fun d q hq => isWeightedHomogeneous_aeval b a f hf_hom hq
  have hΦ_lift : ∀ p, Ideal.Quotient.mkₐ K J (Φhom p) = φ (Ideal.Quotient.mkₐ K I p) := by
    have hcomp : (Ideal.Quotient.mkₐ K J).comp Φhom = φ.toAlgHom.comp (Ideal.Quotient.mkₐ K I) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.coe_comp, Function.comp_apply, Φhom, aeval_X, AlgEquiv.coe_algHom]
      exact (hg_mk i).symm
    intro p
    exact AlgHom.congr_fun hcomp p
  have hΨ_lift : ∀ q, Ideal.Quotient.mkₐ K I (Ψhom q) = φ.symm (Ideal.Quotient.mkₐ K J q) := by
    have hcomp : (Ideal.Quotient.mkₐ K I).comp Ψhom = φ.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K J) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.coe_comp, Function.comp_apply, Ψhom, aeval_X, AlgEquiv.coe_algHom]
      exact (hf_mk j).symm
    intro q
    exact AlgHom.congr_fun hcomp q
  have hΨΦ : Ψhom.comp Φhom = AlgHom.id K (MvPolynomial (Fin n) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hdiff_hom : IsWeightedHomogeneous a (Ψhom (Φhom (X i)) - X i) (a i) :=
      (hΨ_hom (a i) _ (hΦ_hom (a i) _ (isWeightedHomogeneous_X K a i))).sub (isWeightedHomogeneous_X K a i)
    have hdiff_mem : Ψhom (Φhom (X i)) - X i ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ K I (Ψhom (Φhom (X i)) - X i) = 0
      rw [map_sub, hΨ_lift, hΦ_lift, AlgEquiv.symm_apply_apply, sub_self]
    have h0 := hI _ hdiff_mem (a i) hdiff_hom ⟨i, le_refl _⟩
    exact sub_eq_zero.mp h0
  have hΦΨ : Φhom.comp Ψhom = AlgHom.id K (MvPolynomial (Fin m) K) := by
    apply MvPolynomial.algHom_ext
    intro j
    have hdiff_hom : IsWeightedHomogeneous b (Φhom (Ψhom (X j)) - X j) (b j) :=
      (hΦ_hom (b j) _ (hΨ_hom (b j) _ (isWeightedHomogeneous_X K b j))).sub (isWeightedHomogeneous_X K b j)
    have hdiff_mem : Φhom (Ψhom (X j)) - X j ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ K J (Φhom (Ψhom (X j)) - X j) = 0
      rw [map_sub, hΦ_lift, hΨ_lift, AlgEquiv.apply_symm_apply, sub_self]
    have h0 := hJ _ hdiff_mem (b j) hdiff_hom ⟨j, le_refl _⟩
    exact sub_eq_zero.mp h0
  let Φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin m) K :=
    AlgEquiv.ofAlgHom Φhom Ψhom hΦΨ hΨΦ
  have hcard : ∀ d : ℕ,
      (Finset.univ.filter fun i : Fin n => a i = d).card =
      (Finset.univ.filter fun j : Fin m => b j = d).card :=
    card_weight_eq_of_graded_equiv a b ha hb Φ hΦ_hom hΨ_hom
  refine ⟨hcard, Φ, ⟨hΦ_hom, hΦ_lift, ?_⟩, ?_⟩
  · intro p
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mkₐ K I p = 0 ↔ Ideal.Quotient.mkₐ K J (Φhom p) = 0
    rw [hΦ_lift p]
    exact ⟨fun h => by rw [h, map_zero], fun h => φ.injective (by rw [h, map_zero])⟩
  · intro Φ' ⟨hΦ'_hom, hΦ'_lift, _⟩
    apply AlgEquiv.coe_toAlgHom_injective
    apply MvPolynomial.algHom_ext
    intro i
    have hdiff_hom : IsWeightedHomogeneous b (Φ' (X i) - Φ (X i)) (a i) :=
      (hΦ'_hom (a i) (X i) (isWeightedHomogeneous_X K a i)).sub
        (hΦ_hom (a i) (X i) (isWeightedHomogeneous_X K a i))
    have hdiff_mem : Φ' (X i) - Φ (X i) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ K J (Φ' (X i) - Φhom (X i)) = 0
      rw [map_sub, hΦ'_lift, hΦ_lift, sub_self]
    have hex_j : ∃ j : Fin m, a i ≤ b j := by
      have hpos : 0 < (Finset.univ.filter fun i' : Fin n => a i' = a i).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rw [hcard (a i)] at hpos
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, le_of_eq (Finset.mem_filter.mp hj).2.symm⟩
    have h0 := hJ _ hdiff_mem (a i) hdiff_hom hex_j
    exact sub_eq_zero.mp h0

end OMA_mo_355979

theorem OMA.solution : type_of% @OMA.S_mo_355979.main := OMA_mo_355979.main_proof
