import OMAStatements.S_mo_204165
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Tactic.Ring

namespace MO204165Proof

open OMA.S_mo_204165
open scoped BigOperators

section Part1And2

variable {K L ι : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [Fintype ι] [DecidableEq ι]

private lemma repr_eq_B (b : Module.Basis ι K L) (eStar : ι → L)
    (B : LinearMap.BilinForm K L)
    (hdual : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (x : L) (j : ι) :
    b.repr x j = B x (eStar j) := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hdual]
  simp

private lemma eq_sum_eStar (b : Module.Basis ι K L) (eStar : ι → L)
    (B : LinearMap.BilinForm K L)
    (hsym : ∀ x y, B x y = B y x)
    (hdual : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (x : L) :
    x = ∑ i : ι, B (b i) x • eStar i := by
  -- First show eStar is linearly independent and hence a basis, or directly show B-orthogonality
  -- Wait: B (b j) (x - ∑ i, B (b i) x • eStar i) = 0 for all j.
  -- Since B is nondegenerate on the right? We need B (b j) z = 0 ∀ j → z = 0.
  -- That follows from: eStar is a basis! Let's prove eStar is linearly independent:
  have hli : LinearIndependent K eStar := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : B (b i) (∑ j, g j • eStar j) = 0 := by rw [hg, map_zero]
    simp only [map_sum, map_smul, smul_eq_mul, hdual] at h0
    simpa using h0
  by_cases hι : IsEmpty ι
  · have hsub : Subsingleton L := b.repr.toEquiv.subsingleton
    exact Subsingleton.elim _ _
  haveI : Nonempty ι := not_isEmpty_iff.mp hι
  have hsp : ⊤ ≤ Submodule.span K (Set.range eStar) := by
    have hcard : Module.finrank K L = Fintype.card ι := Module.finrank_eq_card_basis b
    exact hli.span_eq_top_of_card_eq_finrank hcard.symm |>.ge
  let bStar : Module.Basis ι K L := Module.Basis.mk hli hsp
  have hbStar : ∀ i, bStar i = eStar i := fun i => Module.Basis.mk_apply hli hsp i
  conv_lhs => rw [← bStar.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbStar i]
  congr 1
  have hBi : B (b i) x = bStar.repr x i := by
    conv_lhs => rw [← bStar.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, hbStar, hdual]
    simp
  exact hBi.symm

private lemma eq_sum_b (b : Module.Basis ι K L) (eStar : ι → L)
    (B : LinearMap.BilinForm K L)
    (hdual : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (x : L) :
    x = ∑ i : ι, B x (eStar i) • b i := by
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_eq_B b eStar B hdual x i]

private lemma trace_eq_sum_B (b : Module.Basis ι K L) (eStar : ι → L)
    (B : LinearMap.BilinForm K L)
    (hsym : ∀ x y, B x y = B y x)
    (hdual : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (T : L →ₗ[K] L) :
    LinearMap.trace K L T = ∑ i : ι, B (T (eStar i)) (b i) := by
  have hli : LinearIndependent K eStar := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : B (b i) (∑ j, g j • eStar j) = 0 := by rw [hg, map_zero]
    simp only [map_sum, map_smul, smul_eq_mul, hdual] at h0
    simpa using h0
  by_cases hι : IsEmpty ι
  · rw [LinearMap.trace_eq_matrix_trace K b T, Matrix.trace]
    simp [Finset.univ_eq_empty]
  haveI : Nonempty ι := not_isEmpty_iff.mp hι
  have hsp : ⊤ ≤ Submodule.span K (Set.range eStar) :=
    (hli.span_eq_top_of_card_eq_finrank (Module.finrank_eq_card_basis b).symm).ge
  let bStar : Module.Basis ι K L := Module.Basis.mk hli hsp
  have hbStar : ∀ i, bStar i = eStar i := fun i => Module.Basis.mk_apply hli hsp i
  rw [LinearMap.trace_eq_matrix_trace K bStar T, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hbStar]
  have hBi : B (b i) (T (eStar i)) = bStar.repr (T (eStar i)) i := by
    conv_lhs => rw [← bStar.sum_repr (T (eStar i))]
    simp only [map_sum, map_smul, smul_eq_mul, hbStar, hdual]
    simp
  rw [hsym, hBi]

private lemma trace_eq_sum_B' (b : Module.Basis ι K L) (eStar : ι → L)
    (B : LinearMap.BilinForm K L)
    (hdual : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (T : L →ₗ[K] L) :
    LinearMap.trace K L T = ∑ i : ι, B (T (b i)) (eStar i) := by
  rw [LinearMap.trace_eq_matrix_trace K b T, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact repr_eq_B b eStar B hdual (T (b i)) i

private lemma adCasimir_eq (b : Module.Basis ι K L) (eStar : ι → L)
    (B : LinearMap.BilinForm K L) (hDual : K)
    (hsym : ∀ x y, B x y = B y x)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hdual : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (hkill : killingForm K L = (2 * hDual) • B)
    (x : L) :
    adCasimir (K := K) b eStar x = (2 * hDual) • x := by
  apply b.ext_elem
  intro j
  rw [repr_eq_B b eStar B hdual, repr_eq_B b eStar B hdual]
  have hB : B (adCasimir (K := K) b eStar x) (eStar j) =
      killingForm K L (eStar j) x := by
    unfold adCasimir
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LieAlgebra.ad_apply, map_sum, LinearMap.sum_apply]
    rw [killingForm_apply_apply, trace_eq_sum_B b eStar B hsym hdual]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply]
    rw [hinv, hsym (b i), ← lie_skew (eStar j), map_neg, LinearMap.neg_apply,
      ← lie_skew x (eStar i), neg_lie, map_neg, LinearMap.neg_apply, neg_neg]
  rw [hB, hkill]
  simp only [LinearMap.smul_apply, smul_eq_mul, hsym (eStar j) x, map_smul]

private lemma sum_B_lie_eq_zero (b : Module.Basis ι K L) (eStar : ι → L)
    (B : LinearMap.BilinForm K L)
    (hsym : ∀ x y, B x y = B y x)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hdual : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
    (y : L) :
    ∑ i : ι, B ⁅eStar i, y⁆ (b i) = 0 := by
  have h1 : ∑ i : ι, B ⁅eStar i, y⁆ (b i) = - LinearMap.trace K L (LieAlgebra.ad K L y) := by
    rw [trace_eq_sum_B b eStar B hsym hdual]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LieAlgebra.ad_apply]
    rw [← lie_skew y (eStar i), map_neg, LinearMap.neg_apply, neg_neg]
  have h2 : ∑ i : ι, B ⁅eStar i, y⁆ (b i) = LinearMap.trace K L (LieAlgebra.ad K L y) := by
    rw [trace_eq_sum_B' b eStar B hdual]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LieAlgebra.ad_apply]
    rw [hinv, hsym (eStar i)]
  have h3 : (2 : K) * LinearMap.trace K L (LieAlgebra.ad K L y) = 0 := by
    linear_combination h1 - h2
  have htr : LinearMap.trace K L (LieAlgebra.ad K L y) = 0 :=
    (mul_eq_zero.mp h3).resolve_left (by norm_num)
  rw [h2, htr]

-- Now Part 2: Sugawara stabilization and commutation.
section Sugawara

variable {V : Type} [AddCommGroup V] [Module K V]
  (b : Module.Basis ι K L) (eStar : ι → L)
  (B : LinearMap.BilinForm K L) (hDual : K)
  (hsym : ∀ x y, B x y = B y x)
  (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
  (hdual : ∀ i j, B (b i) (eStar j) = if i = j then 1 else 0)
  (hkill : killingForm K L = (2 * hDual) • B)
  (k : K) (ρ : L → ℤ → Module.End K V)
  (hρ_add : ∀ m x y, ρ (x + y) m = ρ x m + ρ y m)
  (hρ_smul : ∀ m (c : K) x, ρ (c • x) m = c • ρ x m)
  (hρ_comm : ∀ x y m n,
    ρ x m * ρ y n - ρ y n * ρ x m =
      ρ ⁅x, y⁆ (m + n) +
      (if m + n = 0 then (m : K) * k * B x y else 0) • (1 : Module.End K V))
  (hρ_smooth : ∀ v : V, ∃ N : ℕ, ∀ x : L, ∀ m : ℤ, (N : ℤ) ≤ m → ρ x m v = 0)

include hρ_add hρ_smul in
private lemma ρ_sum {α : Type*} (s : Finset α) (f : α → L) (m : ℤ) :
    ρ (∑ a ∈ s, f a) m = ∑ a ∈ s, ρ (f a) m := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : ρ 0 m = 0 := by
      have := hρ_smul m 0 0
      simpa using this
    simpa using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, hρ_add, ih, Finset.sum_insert ha]

include hρ_add hρ_smul in
private lemma ρ_neg (x : L) (m : ℤ) : ρ (-x) m = - ρ x m := by
  have h := hρ_smul m (-1) x
  simpa using h

-- Swap identity for dual basis sums:
-- ∑ i, ρ([e_i, y], p) * ρ(eStar_i, q) = - ∑ i, ρ(e_i, p) * ρ([eStar_i, y], q)
include hsym hinv hdual hρ_add hρ_smul in
private lemma sum_lie_left_eq_neg_right (y : L) (p q : ℤ) :
    ∑ i : ι, ρ ⁅b i, y⁆ p * ρ (eStar i) q =
      - ∑ i : ι, ρ (b i) p * ρ ⁅eStar i, y⁆ q := by
  have h1 : ∀ i : ι, ⁅b i, y⁆ = ∑ r : ι, B (b i) ⁅y, eStar r⁆ • b r := by
    intro i
    conv_lhs => rw [eq_sum_b b eStar B hdual ⁅b i, y⁆]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hinv]
  calc ∑ i : ι, ρ ⁅b i, y⁆ p * ρ (eStar i) q
      = ∑ i : ι, (∑ r : ι, B (b i) ⁅y, eStar r⁆ • ρ (b r) p) * ρ (eStar i) q := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h1 i, ρ_sum ρ hρ_add hρ_smul]
          congr 1
          refine Finset.sum_congr rfl fun r _ => hρ_smul p _ _
    _ = ∑ r : ι, ρ (b r) p * ∑ i : ι, B (b i) ⁅y, eStar r⁆ • ρ (eStar i) q := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
          rw [Finset.sum_comm]
    _ = ∑ r : ι, ρ (b r) p * ρ ⁅y, eStar r⁆ q := by
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          conv_rhs => rw [eq_sum_eStar b eStar B hsym hdual ⁅y, eStar r⁆]
          rw [ρ_sum ρ hρ_add hρ_smul]
          refine Finset.sum_congr rfl fun i _ => (hρ_smul q _ _).symm
    _ = - ∑ r : ι, ρ (b r) p * ρ ⁅eStar r, y⁆ q := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← lie_skew (eStar r) y, ρ_neg ρ hρ_add hρ_smul, mul_neg, neg_neg]

include hsym hinv hdual hρ_add hρ_smul in
private lemma sum_lie_right_eq_neg_left (y : L) (p q : ℤ) :
    ∑ i : ι, ρ (eStar i) q * ρ ⁅b i, y⁆ p =
      - ∑ i : ι, ρ ⁅eStar i, y⁆ q * ρ (b i) p := by
  have h1 : ∀ i : ι, ⁅b i, y⁆ = ∑ r : ι, B (b i) ⁅y, eStar r⁆ • b r := by
    intro i
    conv_lhs => rw [eq_sum_b b eStar B hdual ⁅b i, y⁆]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hinv]
  calc ∑ i : ι, ρ (eStar i) q * ρ ⁅b i, y⁆ p
      = ∑ i : ι, ρ (eStar i) q * (∑ r : ι, B (b i) ⁅y, eStar r⁆ • ρ (b r) p) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h1 i, ρ_sum ρ hρ_add hρ_smul]
          congr 1
          refine Finset.sum_congr rfl fun r _ => hρ_smul p _ _
    _ = ∑ r : ι, (∑ i : ι, B (b i) ⁅y, eStar r⁆ • ρ (eStar i) q) * ρ (b r) p := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
          rw [Finset.sum_comm]
    _ = ∑ r : ι, ρ ⁅y, eStar r⁆ q * ρ (b r) p := by
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          conv_rhs => rw [eq_sum_eStar b eStar B hsym hdual ⁅y, eStar r⁆]
          rw [ρ_sum ρ hρ_add hρ_smul]
          refine Finset.sum_congr rfl fun i _ => (hρ_smul q _ _).symm
    _ = - ∑ r : ι, ρ ⁅eStar r, y⁆ q * ρ (b r) p := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← lie_skew (eStar r) y, ρ_neg ρ hρ_add hρ_smul, neg_mul, neg_neg]

include hρ_smooth in
private lemma sugawara_stabilizes (n : ℤ) (v : V) :
    ∃ M₀ : ℕ, ∀ M₁ M₂ : ℕ, M₀ ≤ M₁ → M₀ ≤ M₂ →
      sugawaraSum ρ b eStar n M₁ v = sugawaraSum ρ b eStar n M₂ v := by
  obtain ⟨N, hN⟩ := hρ_smooth v
  refine ⟨N + n.natAbs, fun M₁ M₂ hM₁ hM₂ => ?_⟩
  have hvanish : ∀ j : ℤ, (N + n.natAbs : ℕ) < j.natAbs →
      (∑ i : ι, normalOrderTerm ρ (b i) (eStar i) n j) v = 0 := by
    intro j hj
    simp only [LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold normalOrderTerm
    split_ifs with hlt
    · simp only [LinearMap.comp_apply]
      have hnj : (N : ℤ) ≤ n - j := by omega
      rw [hN (eStar i) (n - j) hnj, map_zero]
    · simp only [LinearMap.comp_apply]
      have hjN : (N : ℤ) ≤ j := by omega
      rw [hN (b i) j hjN, map_zero]
  have hEqM : ∀ M : ℕ, N + n.natAbs ≤ M →
      sugawaraSum ρ b eStar n M v = sugawaraSum ρ b eStar n (N + n.natAbs) v := by
    intro M hM
    unfold sugawaraSum
    simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
    congr 1
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun j _ hjnot => ?_
    rw [Finset.mem_Icc] at hjnot
    have hj : (N + n.natAbs : ℕ) < j.natAbs := by omega
    simpa only [LinearMap.coe_sum, Finset.sum_apply] using hvanish j hj
  rw [hEqM M₁ hM₁, hEqM M₂ hM₂]

-- Commutator of a single j-term of Sugawara with ρ(y, m).
private lemma comm_mul_right (A B C : Module.End K V) :
    (A * B) * C - C * (A * B) = A * (B * C - C * B) + (A * C - C * A) * B := by
  noncomm_ring

include hsym hinv hdual hkill hρ_add hρ_smul hρ_comm hρ_smooth in
private lemma sugawara_comm (n m : ℤ) (y : L) (v : V) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      sugawaraSum ρ b eStar n M (ρ y m v) - ρ y m (sugawaraSum ρ b eStar n M v) =
        -((k + hDual) * (m : K)) • ρ y (m + n) v := by
  obtain ⟨N, hN⟩ := hρ_smooth v
  let M₀ : ℕ := N + n.natAbs + 2 * m.natAbs + 1
  refine ⟨M₀, fun M hM => ?_⟩
  -- Define T(p, q) = ∑ i, ρ(b i, p) * ρ([eStar i, y], q)
  -- and    U(p, q) = ∑ i, ρ([eStar i, y], q) * ρ(b i, p)
  -- and    S(j) = if j < 0 then T(j, n - j + m) else U(j, n - j + m)
  let T : ℤ → ℤ → Module.End K V := fun p q => ∑ i : ι, ρ (b i) p * ρ ⁅eStar i, y⁆ q
  let U : ℤ → ℤ → Module.End K V := fun p q => ∑ i : ι, ρ ⁅eStar i, y⁆ q * ρ (b i) p
  let S : ℤ → Module.End K V := fun j => if j < 0 then T j (n - j + m) else U j (n - j + m)
  -- Key identity: U(p, q) - T(p, q) = -(2 * hDual) • ρ(y, p + q)
  have hUT : ∀ p q : ℤ, U p q - T p q = -((2 * hDual) • ρ y (p + q)) := by
    intro p q
    have h1 : U p q - T p q =
        ∑ i : ι, (ρ ⁅eStar i, y⁆ q * ρ (b i) p - ρ (b i) p * ρ ⁅eStar i, y⁆ q) := by
      simp only [U, T, Finset.sum_sub_distrib]
    rw [h1]
    simp_rw [hρ_comm]
    rw [Finset.sum_add_distrib]
    have hcent : ∑ i : ι,
        (if q + p = 0 then (q : K) * k * B ⁅eStar i, y⁆ (b i) else 0) • (1 : Module.End K V) = 0 := by
      by_cases hqp : q + p = 0
      · simp only [hqp, ↓reduceIte, ← Finset.sum_smul, ← Finset.mul_sum,
          sum_B_lie_eq_zero b eStar B hsym hinv hdual y, mul_zero, zero_smul]
      · simp [hqp]
    rw [hcent, add_zero]
    have hlie : ∑ i : ι, ρ ⁅⁅eStar i, y⁆, b i⁆ (q + p) = -((2 * hDual) • ρ y (p + q)) := by
      rw [← ρ_sum ρ hρ_add hρ_smul]
      have hsum : ∑ i : ι, ⁅⁅eStar i, y⁆, b i⁆ = - adCasimir (K := K) b eStar y := by
        unfold adCasimir
        simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← lie_skew (b i), neg_neg]
      rw [hsum, adCasimir_eq b eStar B hDual hsym hinv hdual hkill y,
        ρ_neg ρ hρ_add hρ_smul, hρ_smul, add_comm q p]
    exact hlie
  -- For each j, compute the commutator [∑ i, normalOrderTerm ... n j, ρ y m]
  let term : ℤ → Module.End K V := fun j => ∑ i : ι, normalOrderTerm ρ (b i) (eStar i) n j
  have hterm_comm : ∀ j : ℤ,
      term j * ρ y m - ρ y m * term j =
        (if j < 0 then T j (n - j + m) - T (j + m) (n - j)
         else U j (n - j + m) - U (j + m) (n - j)) +
        (if n - j + m = 0 then ((n - j : ℤ) : K) * k else 0) • ρ y j +
        (if j + m = 0 then (j : K) * k else 0) • ρ y (n - j) := by
    intro j
    have hmul : term j * ρ y m - ρ y m * term j =
        ∑ i : ι, (normalOrderTerm ρ (b i) (eStar i) n j * ρ y m -
          ρ y m * normalOrderTerm ρ (b i) (eStar i) n j) := by
      simp only [term, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hmul]
    by_cases hlt : j < 0
    · simp only [hlt, ↓reduceIte, normalOrderTerm]
      have hcomp : ∀ i : ι,
          (ρ (b i) j).comp (ρ (eStar i) (n - j)) * ρ y m -
          ρ y m * (ρ (b i) j).comp (ρ (eStar i) (n - j)) =
          ρ (b i) j * (ρ (eStar i) (n - j) * ρ y m - ρ y m * ρ (eStar i) (n - j)) +
          (ρ (b i) j * ρ y m - ρ y m * ρ (b i) j) * ρ (eStar i) (n - j) := fun i =>
        comm_mul_right (ρ (b i) j) (ρ (eStar i) (n - j)) (ρ y m)
      simp_rw [hcomp, hρ_comm, mul_add, add_mul, Finset.sum_add_distrib,
        mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      rw [sum_lie_left_eq_neg_right b eStar B hsym hinv hdual ρ hρ_add hρ_smul y (j + m) (n - j)]
      have h1 : ∑ i : ι, (if n - j + m = 0 then (↑(n - j) : K) * k * B (eStar i) y else 0) •
          ρ (b i) j =
          (if n - j + m = 0 then (↑(n - j) : K) * k else 0) • ρ y j := by
        by_cases h0 : n - j + m = 0
        · simp only [h0, ↓reduceIte]
          conv_rhs => rw [eq_sum_b b eStar B hdual y]
          rw [ρ_sum ρ hρ_add hρ_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hρ_smul, smul_smul, hsym (eStar i) y]
        · simp [h0]
      have h2 : ∑ i : ι, (if j + m = 0 then (j : K) * k * B (b i) y else 0) •
          ρ (eStar i) (n - j) =
          (if j + m = 0 then (j : K) * k else 0) • ρ y (n - j) := by
        by_cases h0 : j + m = 0
        · simp only [h0, ↓reduceIte]
          conv_rhs => rw [eq_sum_eStar b eStar B hsym hdual y]
          rw [ρ_sum ρ hρ_add hρ_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hρ_smul, smul_smul]
        · simp [h0]
      rw [h1, h2]
      change T j (n - j + m) + _ + (- T (j + m) (n - j) + _) = _
      abel
    · simp only [hlt, ↓reduceIte, normalOrderTerm]
      have hcomp : ∀ i : ι,
          (ρ (eStar i) (n - j)).comp (ρ (b i) j) * ρ y m -
          ρ y m * (ρ (eStar i) (n - j)).comp (ρ (b i) j) =
          ρ (eStar i) (n - j) * (ρ (b i) j * ρ y m - ρ y m * ρ (b i) j) +
          (ρ (eStar i) (n - j) * ρ y m - ρ y m * ρ (eStar i) (n - j)) * ρ (b i) j := fun i =>
        comm_mul_right (ρ (eStar i) (n - j)) (ρ (b i) j) (ρ y m)
      simp_rw [hcomp, hρ_comm, mul_add, add_mul, Finset.sum_add_distrib,
        mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      rw [sum_lie_right_eq_neg_left b eStar B hsym hinv hdual ρ hρ_add hρ_smul y (j + m) (n - j)]
      have h1 : ∑ i : ι, (if n - j + m = 0 then (↑(n - j) : K) * k * B (eStar i) y else 0) •
          ρ (b i) j =
          (if n - j + m = 0 then (↑(n - j) : K) * k else 0) • ρ y j := by
        by_cases h0 : n - j + m = 0
        · simp only [h0, ↓reduceIte]
          conv_rhs => rw [eq_sum_b b eStar B hdual y]
          rw [ρ_sum ρ hρ_add hρ_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hρ_smul, smul_smul, hsym (eStar i) y]
        · simp [h0]
      have h2 : ∑ i : ι, (if j + m = 0 then (j : K) * k * B (b i) y else 0) •
          ρ (eStar i) (n - j) =
          (if j + m = 0 then (j : K) * k else 0) • ρ y (n - j) := by
        by_cases h0 : j + m = 0
        · simp only [h0, ↓reduceIte]
          conv_rhs => rw [eq_sum_eStar b eStar B hsym hdual y]
          rw [ρ_sum ρ hρ_add hρ_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hρ_smul, smul_smul]
        · simp [h0]
      rw [h1, h2]
      change - U (j + m) (n - j) + _ + (U j (n - j + m) + _) = _
      abel
  -- Express LHS as (2 : K)⁻¹ • (∑ j ∈ Icc (-M) M, (term j * ρ y m - ρ y m * term j)) v
  have hLHS : sugawaraSum ρ b eStar n M (ρ y m v) - ρ y m (sugawaraSum ρ b eStar n M v) =
      (2 : K)⁻¹ • (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (term j * ρ y m - ρ y m * term j)) v := by
    unfold sugawaraSum
    simp only [LinearMap.smul_apply, map_smul, ← smul_sub, LinearMap.coe_sum, Finset.sum_apply,
      map_sum, ← Finset.sum_sub_distrib, LinearMap.sub_apply, Module.End.mul_apply, term]
  rw [hLHS]
  simp_rw [hterm_comm, Finset.sum_add_distrib]
  -- Evaluate the two k-sums:
  have hk1 : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (if n - j + m = 0 then ((n - j : ℤ) : K) * k else 0) • ρ y j =
      (-(m : K) * k) • ρ y (m + n) := by
    have hmem : m + n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      rw [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (m + n)]
    · have h0 : n - (m + n) + m = 0 := by omega
      have h1 : n - (m + n) = -m := by omega
      simp [h0, h1]
    · intro j _ hjne
      have h0 : n - j + m ≠ 0 := by omega
      simp [h0]
    · intro hnot; exact absurd hmem hnot
  have hk2 : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (if j + m = 0 then (j : K) * k else 0) • ρ y (n - j) =
      (-(m : K) * k) • ρ y (m + n) := by
    have hmem : -m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      rw [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (-m)]
    · have h0 : -m + m = 0 := by omega
      have h1 : n - -m = m + n := by omega
      simp [h0, h1]
    · intro j _ hjne
      have h0 : j + m ≠ 0 := by omega
      simp [h0]
    · intro hnot; exact absurd hmem hnot
  rw [hk1, hk2]
  -- Now evaluate the main Lie-bracket sum applied to v:
  -- For any j with |j| ≥ N + |n| + |m| + 1, S j v = 0!
  have hS_vanish : ∀ j : ℤ, (N + n.natAbs + m.natAbs : ℕ) < j.natAbs → S j v = 0 := by
    intro j hj
    dsimp only [S]
    split_ifs with hlt
    · simp only [T, LinearMap.coe_sum, Finset.sum_apply, Module.End.mul_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hq : (N : ℤ) ≤ n - j + m := by omega
      rw [hN ⁅eStar i, y⁆ (n - j + m) hq, map_zero]
    · simp only [U, LinearMap.coe_sum, Finset.sum_apply, Module.End.mul_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hp : (N : ℤ) ≤ j := by omega
      rw [hN (b i) j hp, map_zero]
  -- Telescoping: ∑ j ∈ Icc (-M) M, (S j - S (j + m)) v = 0
  have htele : (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (S j - S (j + m))) v = 0 := by
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply, Finset.sum_sub_distrib]
    have hshift : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), S (j + m) v =
        ∑ j ∈ Finset.Icc (-(M : ℤ) + m) ((M : ℤ) + m), S j v := by
      refine Finset.sum_bij (fun j _ => j + m) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj; refine ⟨j - m, ?_, by omega⟩; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j _; rfl
    rw [hshift]
    let R : ℤ := (M : ℤ) + m.natAbs
    have hL : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), S j v =
        ∑ j ∈ Finset.Icc (-R) R, S j v := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun j _ hjnot => ?_
      rw [Finset.mem_Icc] at hjnot
      exact hS_vanish j (by omega)
    have hR : ∑ j ∈ Finset.Icc (-(M : ℤ) + m) ((M : ℤ) + m), S j v =
        ∑ j ∈ Finset.Icc (-R) R, S j v := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun j _ hjnot => ?_
      rw [Finset.mem_Icc] at hjnot
      exact hS_vanish j (by omega)
    rw [hL, hR, sub_self]
  -- Difference between each summand and (S j - S (j + m)):
  have hdiff_sum : (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (if j < 0 then T j (n - j + m) - T (j + m) (n - j)
       else U j (n - j + m) - U (j + m) (n - j))) v =
      (-((2 * hDual) * (m : K))) • ρ y (m + n) v := by
    have hrew : ∀ j : ℤ,
        (if j < 0 then T j (n - j + m) - T (j + m) (n - j)
         else U j (n - j + m) - U (j + m) (n - j)) =
        (S j - S (j + m)) +
        (if j < 0 ∧ 0 ≤ j + m then U (j + m) (n - j) - T (j + m) (n - j)
         else if 0 ≤ j ∧ j + m < 0 then T (j + m) (n - j) - U (j + m) (n - j)
         else 0) := by
      intro j
      dsimp only [S]
      have harg : n - (j + m) + m = n - j := by omega
      rw [harg]
      by_cases h1 : j < 0 <;> by_cases h2 : j + m < 0
      · have h3 : ¬ (0 ≤ j + m) := by omega
        have h4 : ¬ (0 ≤ j) := by omega
        simp [h1, h2, h3, h4]
      · have h3 : 0 ≤ j + m := by omega
        simp [h1, h2, h3]
      · have h3 : 0 ≤ j := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (0 ≤ j ∧ j + m < 0) := by omega
        simp [h1, h2, h3]
    simp_rw [hrew, Finset.sum_add_distrib, LinearMap.add_apply, htele, zero_add]
    have hUT' : ∀ j : ℤ, U (j + m) (n - j) - T (j + m) (n - j) = -((2 * hDual) • ρ y (m + n)) := by
      intro j
      have h := hUT (j + m) (n - j)
      have harg : j + m + (n - j) = m + n := by omega
      rwa [harg] at h
    have hTU' : ∀ j : ℤ, T (j + m) (n - j) - U (j + m) (n - j) = (2 * hDual) • ρ y (m + n) := by
      intro j
      have h := hUT' j
      calc T (j + m) (n - j) - U (j + m) (n - j)
          = -(U (j + m) (n - j) - T (j + m) (n - j)) := by abel
        _ = (2 * hDual) • ρ y (m + n) := by rw [h, neg_neg]
    by_cases hm : 0 ≤ m
    · have hfilt : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if j < 0 ∧ 0 ≤ j + m then U (j + m) (n - j) - T (j + m) (n - j)
           else if 0 ≤ j ∧ j + m < 0 then T (j + m) (n - j) - U (j + m) (n - j)
           else 0) =
          ∑ j ∈ Finset.Ico (-m) 0, -((2 * hDual) • ρ y (m + n)) := by
        have hsub : Finset.Ico (-m) 0 ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
          fun j hj => by rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have h1 : j < 0 ∧ 0 ≤ j + m := by omega
          simp [h1, hUT']
        · intro j _ hjnot
          rw [Finset.mem_Ico] at hjnot
          have h1 : ¬ (j < 0 ∧ 0 ≤ j + m) := by omega
          have h2 : ¬ (0 ≤ j ∧ j + m < 0) := by omega
          simp [h1, h2]
      rw [hfilt, Finset.sum_const, Int.card_Ico, sub_neg_eq_add, zero_add]
      have htoNat : (m.toNat : K) = (m : K) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hm]
      simp only [LinearMap.smul_apply, LinearMap.neg_apply, smul_neg]
      rw [← Nat.cast_smul_eq_nsmul K, htoNat, smul_smul, ← neg_smul, mul_comm (m : K)]
    · have hfilt : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if j < 0 ∧ 0 ≤ j + m then U (j + m) (n - j) - T (j + m) (n - j)
           else if 0 ≤ j ∧ j + m < 0 then T (j + m) (n - j) - U (j + m) (n - j)
           else 0) =
          ∑ j ∈ Finset.Ico 0 (-m), (2 * hDual) • ρ y (m + n) := by
        have hsub : Finset.Ico 0 (-m) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
          fun j hj => by rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have h1 : ¬ (j < 0 ∧ 0 ≤ j + m) := by omega
          have h2 : 0 ≤ j ∧ j + m < 0 := by omega
          simp [h1, h2, hTU']
        · intro j _ hjnot
          rw [Finset.mem_Ico] at hjnot
          have h1 : ¬ (j < 0 ∧ 0 ≤ j + m) := by omega
          have h2 : ¬ (0 ≤ j ∧ j + m < 0) := by omega
          simp [h1, h2]
      rw [hfilt, Finset.sum_const, Int.card_Ico, sub_zero]
      have htoNat : ((-m).toNat : K) = -(m : K) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
      simp only [LinearMap.smul_apply]
      rw [← Nat.cast_smul_eq_nsmul K, htoNat, smul_smul]
      congr 1
      ring
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hdiff_sum]
  rw [← add_smul, ← add_smul, smul_smul]
  congr 1
  have h2 : (2 : K) ≠ 0 := by norm_num
  field_simp [h2]
  ring

end Sugawara

end Part1And2

-- Part 3: killingForm K (sl (Fin n) K) X Y = (2 * n) * (X * Y).trace for n ≥ 2.
section Part3

variable {K : Type} [Field K] [CharZero K]

private def doubleCommMap {n : ℕ} (X Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun Z := X * (Y * Z - Z * Y) - (Y * Z - Z * Y) * X
  map_add' Z₁ Z₂ := by noncomm_ring
  map_smul' c Z := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub]

private lemma trace_doubleCommMap (n : ℕ) (X Y : Matrix (Fin n) (Fin n) K)
    (hX : X.trace = 0) (hY : Y.trace = 0) :
    LinearMap.trace K (Matrix (Fin n) (Fin n) K) (doubleCommMap X Y) =
      (2 * (n : K)) * (X * Y).trace := by
  let b := Matrix.stdBasis K (Fin n) (Fin n)
  rw [LinearMap.trace_eq_matrix_trace K b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, doubleCommMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hrepr : ∀ (M : Matrix (Fin n) (Fin n) K) (p : Fin n × Fin n),
      b.repr M p = M p.1 p.2 := fun M p => by
    simp [b, Matrix.stdBasis]
  simp_rw [hrepr]
  have hentry : ∀ (p : Fin n × Fin n),
      (X * (Y * b p - b p * Y) - (Y * b p - b p * Y) * X) p.1 p.2 =
        (X * Y) p.1 p.1 - X p.1 p.1 * Y p.2 p.2 - Y p.1 p.1 * X p.2 p.2 + (Y * X) p.2 p.2 := by
    rintro ⟨i, j⟩
    have hb : b (i, j) = Matrix.single i j (1 : K) := Matrix.stdBasis_eq_single K i j
    rw [hb]
    simp only [mul_sub, sub_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply]
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul, and_true, true_and,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 : ∑ k : Fin n, X i k * Y k i = (X * Y) i i := rfl
    have h2 : ∑ k : Fin n, Y j k * X k j = (Y * X) j j := rfl
    have h3 : (∑ x : Fin n, X i x * ∑ x_1 : Fin n, if i = x ∧ j = x_1 then Y x_1 j else 0) =
        X i i * Y j j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi
        have : ∀ x_1 : Fin n, ¬ (i = x ∧ j = x_1) := fun _ h => hxi h.1.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h4 : (∑ x : Fin n, (∑ x_1 : Fin n, if i = x_1 ∧ j = x then Y i x_1 else 0) * X x j) =
        Y i i * X j j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        have : ∀ x_1 : Fin n, ¬ (i = x_1 ∧ j = x) := fun _ h => hxj h.2.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, h2, h3, h4]
    ring
  simp_rw [hentry, Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  change (n : K) * (X * Y).trace - X.trace * Y.trace - Y.trace * X.trace +
      (n : K) * (Y * X).trace = (2 * (n : K)) * (X * Y).trace
  rw [hX, hY, Matrix.trace_mul_comm Y X]
  ring

private lemma sl_trace_zero {n : ℕ} (Z : LieAlgebra.SpecialLinear.sl (Fin n) K) :
    Z.1.trace = 0 := Z.2

private lemma killingForm_sl (n : ℕ) (hn : 2 ≤ n)
    (X Y : LieAlgebra.SpecialLinear.sl (Fin n) K) :
    killingForm K (LieAlgebra.SpecialLinear.sl (Fin n) K) X Y =
      (2 * (n : K)) * Matrix.trace (X.1 * Y.1) := by
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let slVal : LieAlgebra.SpecialLinear.sl (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Z => Z.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let toSl : Matrix (Fin n) (Fin n) K →ₗ[K] LieAlgebra.SpecialLinear.sl (Fin n) K :=
    { toFun := fun A => ⟨A - ((n : K)⁻¹ * A.trace) • (1 : Matrix (Fin n) (Fin n) K), by
        change Matrix.trace (A - ((n : K)⁻¹ * A.trace) • (1 : Matrix (Fin n) (Fin n) K)) = 0
        rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        field_simp [hn0]
        ring⟩
      map_add' := fun A B => by
        ext i j
        simp only [AddMemClass.coe_add, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.trace_add, smul_eq_mul, mul_add]
        ring
      map_smul' := fun c A => by
        ext i j
        simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.sub_apply, Matrix.trace_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }
  let fromProd : LieAlgebra.SpecialLinear.sl (Fin n) K × K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    slVal.comp (LinearMap.fst K _ _) +
      ((n : K)⁻¹ • (LinearMap.toSpanSingleton K (Matrix (Fin n) (Fin n) K) 1)).comp
        (LinearMap.snd K _ _)
  let e : Matrix (Fin n) (Fin n) K ≃ₗ[K] LieAlgebra.SpecialLinear.sl (Fin n) K × K :=
    LinearEquiv.ofLinear (toSl.prod (Matrix.traceLinearMap (Fin n) K K)) fromProd
      (by
        apply LinearMap.ext
        rintro ⟨Z, c⟩
        apply Prod.ext
        · ext i j
          have hZ : Z.1.trace = 0 := sl_trace_zero Z
          simp [fromProd, slVal, toSl, hZ]
          field_simp [hn0]
          ring
        · have hZ : Z.1.trace = 0 := sl_trace_zero Z
          simp [fromProd, slVal, hZ]
          field_simp [hn0])
      (by
        apply LinearMap.ext
        intro A
        ext i j
        simp [fromProd, slVal, toSl]
        ring)
  let Tmat : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K := doubleCommMap X.1 Y.1
  let Tsl : LieAlgebra.SpecialLinear.sl (Fin n) K →ₗ[K] LieAlgebra.SpecialLinear.sl (Fin n) K :=
    (LieAlgebra.ad K (LieAlgebra.SpecialLinear.sl (Fin n) K) X).comp
      (LieAlgebra.ad K (LieAlgebra.SpecialLinear.sl (Fin n) K) Y)
  have hTmat : ∀ (Z : LieAlgebra.SpecialLinear.sl (Fin n) K) (c : K),
      Tmat (e.symm (Z, c)) = (Tsl Z).1 := by
    intro Z c
    change doubleCommMap X.1 Y.1 (Z.1 + (n : K)⁻¹ • (c • (1 : Matrix (Fin n) (Fin n) K))) =
      (Tsl Z).1
    simp only [doubleCommMap, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : Y.1 * (Z.1 + (n : K)⁻¹ • (c • (1 : Matrix (Fin n) (Fin n) K))) -
        (Z.1 + (n : K)⁻¹ • (c • (1 : Matrix (Fin n) (Fin n) K))) * Y.1 =
        Y.1 * Z.1 - Z.1 * Y.1 := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      abel
    rw [h1]
    rfl
  have hconj : e.conj Tmat = LinearMap.prodMap Tsl (0 : K →ₗ[K] K) := by
    apply LinearMap.ext
    rintro ⟨Z, c⟩
    apply Prod.ext
    · ext i j
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.prodMap_apply, LinearMap.zero_apply]
      rw [hTmat Z c]
      have htr : (Tsl Z).1.trace = 0 := sl_trace_zero (Tsl Z)
      simp [e, toSl, htr]
    · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.prodMap_apply, LinearMap.zero_apply]
      rw [hTmat Z c]
      exact sl_trace_zero (Tsl Z)
  have htr_eq : LinearMap.trace K _ Tsl = LinearMap.trace K _ Tmat := by
    have h1 := LinearMap.trace_conj' Tmat e
    rw [hconj, LinearMap.trace_prodMap', map_zero, add_zero] at h1
    exact h1
  rw [killingForm_apply_apply]
  change LinearMap.trace K _ Tsl = (2 * (n : K)) * Matrix.trace (X.1 * Y.1)
  rw [htr_eq]
  exact trace_doubleCommMap n X.1 Y.1 (sl_trace_zero X) (sl_trace_zero Y)

end Part3

theorem main_proof : type_of% @OMA.S_mo_204165.main := by
  refine ⟨?_, ?_⟩
  · intro K L ι _ _ _ _ _ _ b eStar B hDual hsym hinv hdual hkill
    refine ⟨adCasimir_eq b eStar B hDual hsym hinv hdual hkill, ?_⟩
    intro V _ _ k ρ hρ_add hρ_smul hρ_comm hρ_smooth
    refine ⟨sugawara_stabilizes b eStar ρ hρ_smooth,
      sugawara_comm b eStar B hDual hsym hinv hdual hkill k ρ hρ_add hρ_smul hρ_comm hρ_smooth,
      ?_, ?_⟩
    · intro hne n m y v
      obtain ⟨M₀, hM₀⟩ :=
        sugawara_comm b eStar B hDual hsym hinv hdual hkill k ρ hρ_add hρ_smul hρ_comm hρ_smooth
          n m y v
      refine ⟨M₀, fun M hM => ?_⟩
      dsimp only
      simp only [LinearMap.smul_apply, map_smul, ← smul_sub, hM₀ M hM, smul_smul]
      congr 1
      field_simp [hne]
    · intro hcrit n m y v
      obtain ⟨M₀, hM₀⟩ :=
        sugawara_comm b eStar B hDual hsym hinv hdual hkill k ρ hρ_add hρ_smul hρ_comm hρ_smooth
          n m y v
      refine ⟨M₀, fun M hM => ?_⟩
      have h0 := hM₀ M hM
      rw [hcrit, neg_add_cancel, zero_mul, neg_zero, zero_smul, sub_eq_zero] at h0
      exact h0
  · intro K _ _ n hn X Y
    exact killingForm_sl n hn X Y

end MO204165Proof

theorem OMA.solution : type_of% @OMA.S_mo_204165.main := MO204165Proof.main_proof
