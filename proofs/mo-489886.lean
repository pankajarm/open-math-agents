import OMAStatements.S_mo_489886

noncomputable section

namespace OMA.S_mo_489886
open Polynomial

/-! ## Part 1: Locality Obstructions -/

private lemma eps_iter_D {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (ε : R →ₐ[K] K) (hεD : ∀ x, ε (D x) = 0) :
    ∀ j : ℕ, j ≠ 0 → ∀ x, ε ((D^[j]) x) = 0 := by
  intro j hj x
  cases j with
  | zero => exact absurd rfl hj
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact hεD _

private lemma t_D_iter_D {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (t : R →ₗ[K] K) (htDD : ∀ x, t (D (D x)) = 0) :
    ∀ j : ℕ, j ≠ 0 → ∀ x, t (D ((D^[j]) x)) = 0 := by
  intro j hj x
  cases j with
  | zero => exact absurd rfl hj
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact htDD _

private lemma eps_B_current_zero {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (ε : R →ₐ[K] K) (hεD : ∀ x, ε (D x) = 0)
    (B : LambdaBracket K R) (hB : localRules D B)
    (x : R) {n : ℕ} (f g : Fin n → R) :
    ε (B x (current D f g) 0) = 0 := by
  unfold current
  rw [map_sum, Finsupp.finsetSum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [hB.1, hB.2.1, map_add, map_mul, map_mul, hεD, hεD, mul_zero, mul_zero, add_zero]

private lemma eps_B_skew {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (ε : R →ₐ[K] K) (hεD : ∀ x, ε (D x) = 0)
    (B : LambdaBracket K R) (hB : localRules D B) (x y : R) :
    ε (B x y 0) = -ε (B y x 0) := by
  rw [hB.2.2.2 x y, map_neg, map_sum]
  by_cases h0 : (0 : ℕ) ∈ (B y x).support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [map_mul, eps_iter_D D ε hεD j hj, mul_zero]
    · intro h; exact absurd h0 h
  · have hzero : B y x 0 = 0 := by
      simpa [Finsupp.mem_support_iff] using h0
    rw [hzero, map_zero, neg_zero]
    have hsum : ∑ j ∈ (B y x).support, ε ((-1 : R) ^ j * (D^[j]) (B y x j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
      rw [map_mul, eps_iter_D D ε hεD j hj0, mul_zero]
    rw [hsum, neg_zero]

private lemma t_D_B_skew {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (t : R →ₗ[K] K) (htDD : ∀ x, t (D (D x)) = 0)
    (B : LambdaBracket K R) (hB : localRules D B) (x y : R) :
    t (D (B x y 0)) = -t (D (B y x 0)) := by
  rw [hB.2.2.2 x y, map_neg, map_neg, map_sum, map_sum]
  by_cases h0 : (0 : ℕ) ∈ (B y x).support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      have hconst : D ((-1 : R) ^ j * (D^[j]) (B y x j)) =
          (-1 : R) ^ j * D ((D^[j]) (B y x j)) := by
        rw [D.leibniz]
        have hpow : D ((-1 : R) ^ j) = 0 := by
          have : ((-1 : R) ^ j) = algebraMap K R ((-1 : K) ^ j) := by simp
          rw [this, Derivation.map_algebraMap]
        rw [hpow, smul_zero, add_zero, smul_eq_mul]
      rw [hconst]
      have hsmul : (-1 : R) ^ j * D ((D^[j]) (B y x j)) =
          ((-1 : K) ^ j) • D ((D^[j]) (B y x j)) := by
        rw [Algebra.smul_def]; simp
      rw [hsmul, map_smul, t_D_iter_D D t htDD j hj, smul_zero]
    · intro h; exact absurd h0 h
  · have hzero : B y x 0 = 0 := by
      simpa [Finsupp.mem_support_iff] using h0
    rw [hzero, map_zero, map_zero, neg_zero]
    have hsum : ∑ j ∈ (B y x).support, t (D ((-1 : R) ^ j * (D^[j]) (B y x j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
      have hconst : D ((-1 : R) ^ j * (D^[j]) (B y x j)) =
          (-1 : R) ^ j * D ((D^[j]) (B y x j)) := by
        rw [D.leibniz]
        have hpow : D ((-1 : R) ^ j) = 0 := by
          have : ((-1 : R) ^ j) = algebraMap K R ((-1 : K) ^ j) := by simp
          rw [this, Derivation.map_algebraMap]
        rw [hpow, smul_zero, add_zero, smul_eq_mul]
      rw [hconst]
      have hsmul : (-1 : R) ^ j * D ((D^[j]) (B y x j)) =
          ((-1 : K) ^ j) • D ((D^[j]) (B y x j)) := by
        rw [Algebra.smul_def]; simp
      rw [hsmul, map_smul, t_D_iter_D D t htDD j hj0, smul_zero]
    rw [hsum, neg_zero]

private lemma t_D_mul_D {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (ε : R →ₐ[K] K) (t : R →ₗ[K] K)
    (hεD : ∀ x, ε (D x) = 0)
    (ht_leib : ∀ x y, t (x * y) = ε x * t y + ε y * t x)
    (htDD : ∀ x, t (D (D x)) = 0)
    (u v : R) :
    t (D (u * D v)) = 0 := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, ht_leib, ht_leib,
      htDD, hεD, hεD, hεD]
  simp

private lemma t_D_B_current_zero {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (ε : R →ₐ[K] K) (t : R →ₗ[K] K)
    (hεD : ∀ x, ε (D x) = 0)
    (ht_leib : ∀ x y, t (x * y) = ε x * t y + ε y * t x)
    (htDD : ∀ x, t (D (D x)) = 0)
    (B : LambdaBracket K R) (hB : localRules D B)
    (x : R) {n : ℕ} (f g : Fin n → R) :
    t (D (B x (current D f g) 0)) = 0 := by
  unfold current
  rw [map_sum, Finsupp.finsetSum_apply, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [hB.1, hB.2.1, map_add, map_add, t_D_mul_D D ε t hεD ht_leib htDD,
      t_D_mul_D D ε t hεD ht_leib htDD, add_zero]

private lemma part1 (K : Type*) [Field K] :
    ∀ (R : Type*) [CommRing R] [Algebra K R] (D : Derivation K R R)
      (ε : R →ₐ[K] K) (t : R →ₗ[K] K), (∀ x, ε (D x) = 0) →
      (∀ x y, t (x * y) = ε x * t y + ε y * t x) → (∀ x, t (D (D x)) = 0) →
      ∀ B : LambdaBracket K R, localRules D B →
      ∀ (n m l : ℕ) (f g : Fin n → R) (h k : Fin m → R) (a b : Fin l → R) (κ : K),
        B (current D f g) (current D h k) 0 = current D a b →
        B (current D f g) (current D h k) 1 = algebraMap K R κ →
        κ = 0 ∧ ∑ i, ε (b i) * t (D (a i)) = 0 := by
  intro R _ _ D ε t hεD ht_leib htDD B hB n m l f g h k a b κ h0 h1
  let X := current D f g
  have hεX : ∀ y, ε (B X y 0) = 0 := by
    intro y
    rw [eps_B_skew D ε hεD B hB X y, eps_B_current_zero D ε hεD B hB y f g, neg_zero]
  have htDX : ∀ y, t (D (B X y 0)) = 0 := by
    intro y
    rw [t_D_B_skew D t htDD B hB X y, t_D_B_current_zero D ε t hεD ht_leib htDD B hB y f g,
        neg_zero]
  constructor
  · have hκ : ε (B X (current D h k) 1) = κ := by
      rw [h1, AlgHom.commutes]
      rfl
    rw [← hκ]
    unfold current
    rw [map_sum, Finsupp.finsetSum_apply, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [hB.1, hB.2.2.1, map_add, map_mul, map_mul, map_add, hεD, hεX, hεD,
        mul_zero, add_zero, mul_zero, add_zero]
  · have ht_cur : t (current D a b) = ∑ i, ε (b i) * t (D (a i)) := by
      unfold current
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ht_leib, hεD, zero_mul, add_zero]
    rw [← ht_cur, ← h0]
    change t (B X (current D h k) 0) = 0
    unfold current
    rw [map_sum, Finsupp.finsetSum_apply, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [hB.1, hB.2.1, map_add, ht_leib, ht_leib, hεX, hεD, hεD, htDX]
    simp

/-! ## Part 2: Polynomial Differential Equation Obstruction -/

private lemma eq_zero_of_derivative_eq_neg {K : Type*} [Field K] {f : K[X]}
    (hf : derivative f = -f) : f = 0 := by
  by_contra hne
  by_cases hdeg : f.natDegree = 0
  · have hder : derivative f = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.derivative_C]
    rw [hder] at hf
    exact hne (neg_eq_zero.mp hf.symm)
  · have hlt : (derivative f).natDegree < f.natDegree :=
      lt_of_le_of_lt (Polynomial.natDegree_derivative_le f) (Nat.pred_lt hdeg)
    rw [hf, Polynomial.natDegree_neg] at hlt
    exact lt_irrefl _ hlt

private lemma part2 (K : Type*) [Field K] :
    ¬∃ f g h k : K[X], derivative f = -f ∧ derivative g = -g ∧ f * k - g * h = 1 := by
  rintro ⟨f, g, h, k, hf, hg, hdet⟩
  rw [eq_zero_of_derivative_eq_neg hf, eq_zero_of_derivative_eq_neg hg] at hdet
  simp at hdet

end OMA.S_mo_489886

theorem OMA.solution : type_of% @OMA.S_mo_489886.main := fun K _ =>
  ⟨OMA.S_mo_489886.part1 K, OMA.S_mo_489886.part2 K⟩
