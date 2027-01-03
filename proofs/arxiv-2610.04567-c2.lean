import OMAStatements.S_arxiv_2610_04567_c2

/-!
# Proof of `arxiv-2610.04567-c2`: Crossed-Heinz inequalities

Source: https://arxiv.org/abs/2610.04567 (Mohammad Sababheh and Jean-Christophe Bourin,
Crossed-Heinz Inequalities)
Credit: @pankajarm, @ceejcake, @TheBeems

Prior edition credits:
- Parent statement `statements/arxiv-2610.04567.lean` (PR #95757): @ceejcake.
- Parent first proof `proofs/arxiv-2610.04567.lean` (PR #96233): @ceejcake.
- Parent shortened proof on `main` (PR #285846): @TheBeems (adapted for Conjunct 1).
- This completing edition `arxiv-2610.04567-c2` (two-by-two crossed-Heinz
  inequalities for Ky Fan 1- and 2-norms, Frobenius norm, and all symmetric gauge
  functions, plus arbitrary-dimension anticommutator bounds for `p = q > 0`):
  @pankajarm.
-/

namespace OMA.P_arxiv_2610_04567_c2

open Polynomial Matrix OMA.S_arxiv_2610_04567_c2

/-! ## Part 1: Parent Lemmas 3.2-3.4 (adapted from @ceejcake PR #96233 and @TheBeems PR #285846) -/

lemma charpoly_eq (N : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ) (ht : N.trace = u + v)
    (hd : N.det = u * v) : N.charpoly = (X - C u) * (X - C v) := by
  rw [Matrix.charpoly_fin_two, ht, hd, C_add, C_mul]
  ring

lemma sv_exist (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSingularValues M ((rPlus M + rMinus M) / 2) |(rPlus M - rMinus M) / 2| := by
  have hp : rPlus M ^ 2 = (M 0 0 + M 1 1) ^ 2 + (M 0 1 - M 1 0) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hq : rMinus M ^ 2 = (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hp0 : 0 ≤ rPlus M := Real.sqrt_nonneg _
  have hq0 : 0 ≤ rMinus M := Real.sqrt_nonneg _
  refine ⟨?_, abs_nonneg _, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · apply charpoly_eq
    · rw [sq_abs, Matrix.trace_fin_two]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      nlinarith
    · rw [sq_abs, Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two]
      have h1 : (rPlus M + rMinus M) / 2 * ((rPlus M - rMinus M) / 2)
          = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by nlinarith
      rw [← h1]
      ring

lemma sv_uniq (M : Matrix (Fin 2) (Fin 2) ℝ) (s₁ s₂ t₁ t₂ : ℝ)
    (hs : IsSingularValues M s₁ s₂) (ht : IsSingularValues M t₁ t₂) :
    s₁ = t₁ ∧ s₂ = t₂ := by
  let values (p : ℝ[X]) := (p.roots.map Real.sqrt).sort (· ≥ ·)
  have sorted (a b : ℝ) (hab : b ≤ a) (hb : 0 ≤ b) :
      values ((X - C (a ^ 2)) * (X - C (b ^ 2))) = [a, b] := by
    have h := mul_ne_zero (X_sub_C_ne_zero (a ^ 2)) (X_sub_C_ne_zero (b ^ 2))
    have hm : (((X - C (a ^ 2)) * (X - C (b ^ 2))).roots.map Real.sqrt) =
        a ::ₘ ({b} : Multiset ℝ) := by
      rw [roots_mul h, roots_X_sub_C, roots_X_sub_C]
      simp [Real.sqrt_sq (hb.trans hab), Real.sqrt_sq hb, Multiset.singleton_add]
    unfold values
    rw [hm, Multiset.sort_cons a {b} (· ≥ ·) (by simpa using hab), Multiset.sort_singleton]
  simpa only [sorted _ _ hs.1 hs.2.1, sorted _ _ ht.1 ht.2.1, List.cons.injEq, eq_self, and_true] using
    congrArg values (hs.2.2.symm.trans ht.2.2)

lemma conjunct1 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
    IsSingularValues M ((rPlus M + rMinus M) / 2) |(rPlus M - rMinus M) / 2| ∧
    (∀ s₁ s₂ : ℝ, IsSingularValues M s₁ s₂ →
      s₁ = (rPlus M + rMinus M) / 2 ∧ s₂ = |(rPlus M - rMinus M) / 2| ∧
      s₁ + s₂ = max (rPlus M) (rMinus M)) := by
  intro M
  refine ⟨sv_exist M, fun s₁ s₂ hs => ?_⟩
  obtain ⟨h1, h2⟩ := sv_uniq M s₁ s₂ _ _ hs (sv_exist M)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  rcases le_total (rPlus M) (rMinus M) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring

/-! ## Part 2: Properties of `frobNormSq`, `psdPow`, and orthogonal invariance -/

lemma frobNormSq_eq_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq M = (Mᵀ * M).trace := by
  unfold frobNormSq
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

lemma frobNormSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma psdPow_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (p : ℝ) :
    (psdPow A hA p)ᵀ = psdPow A hA p := by
  unfold psdPow
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_assoc]

lemma psdPow_mul_psdPow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    psdPow A hA p * psdPow A hA q = psdPow A hA (p + q) := by
  unfold psdPow
  set U := hA.isHermitian.eigenvectorUnitary.1
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hdiag : diagonal (fun i => hA.isHermitian.eigenvalues i ^ p) *
      diagonal (fun i => hA.isHermitian.eigenvalues i ^ q) =
      diagonal (fun i => hA.isHermitian.eigenvalues i ^ (p + q)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    exact (Real.rpow_add' (hA.eigenvalues_nonneg i) (by linarith)).symm
  calc
    (U * diagonal (fun i => hA.isHermitian.eigenvalues i ^ p) * star U) *
        (U * diagonal (fun i => hA.isHermitian.eigenvalues i ^ q) * star U)
      = U * diagonal (fun i => hA.isHermitian.eigenvalues i ^ p) * (star U * U) *
          diagonal (fun i => hA.isHermitian.eigenvalues i ^ q) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => hA.isHermitian.eigenvalues i ^ p) *
          diagonal (fun i => hA.isHermitian.eigenvalues i ^ q)) * star U := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => hA.isHermitian.eigenvalues i ^ (p + q)) * star U := by
          rw [hdiag]

lemma rPlus_sq_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    rPlus M ^ 2 = (Mᵀ * M).trace + 2 * M.det := by
  rw [rPlus, Real.sq_sqrt (by positivity), Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

lemma rMinus_sq_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    rMinus M ^ 2 = (Mᵀ * M).trace - 2 * M.det := by
  rw [rMinus, Real.sq_sqrt (by positivity), Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

lemma frobNormSq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    frobNormSq M = (rPlus M ^ 2 + rMinus M ^ 2) / 2 := by
  rw [frobNormSq_eq_trace, rPlus_sq_eq, rMinus_sq_eq]
  ring

lemma trace_conj_orth {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℝ)
    (hU : U * Uᵀ = 1) : (Uᵀ * M * U).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

lemma frobNormSq_conj_orth {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℝ)
    (hU1 : U * Uᵀ = 1) (_hU2 : Uᵀ * U = 1) :
    frobNormSq (Uᵀ * M * U) = frobNormSq M := by
  rw [frobNormSq_eq_trace, frobNormSq_eq_trace]
  have h : (Uᵀ * M * U)ᵀ * (Uᵀ * M * U) = Uᵀ * (Mᵀ * M) * U := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hU1, Matrix.one_mul]
  rw [h, trace_conj_orth U (Mᵀ * M) hU1]

lemma rPlus_conj_orth (U M : Matrix (Fin 2) (Fin 2) ℝ)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) :
    rPlus (Uᵀ * M * U) = rPlus M := by
  have hsq : rPlus (Uᵀ * M * U) ^ 2 = rPlus M ^ 2 := by
    rw [rPlus_sq_eq, rPlus_sq_eq]
    have htr : ((Uᵀ * M * U)ᵀ * (Uᵀ * M * U)).trace = (Mᵀ * M).trace := by
      rw [← frobNormSq_eq_trace, ← frobNormSq_eq_trace, frobNormSq_conj_orth U M hU1 hU2]
    have hdet : (Uᵀ * M * U).det = M.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hd : U.det * U.det = 1 := by
        have := congrArg Matrix.det hU1
        rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      linear_combination M.det * hd
    rw [htr, hdet]
  have h1 : 0 ≤ rPlus (Uᵀ * M * U) := Real.sqrt_nonneg _
  have h2 : 0 ≤ rPlus M := Real.sqrt_nonneg _
  nlinarith

lemma rMinus_conj_orth (U M : Matrix (Fin 2) (Fin 2) ℝ)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) :
    rMinus (Uᵀ * M * U) = rMinus M := by
  have hsq : rMinus (Uᵀ * M * U) ^ 2 = rMinus M ^ 2 := by
    rw [rMinus_sq_eq, rMinus_sq_eq]
    have htr : ((Uᵀ * M * U)ᵀ * (Uᵀ * M * U)).trace = (Mᵀ * M).trace := by
      rw [← frobNormSq_eq_trace, ← frobNormSq_eq_trace, frobNormSq_conj_orth U M hU1 hU2]
    have hdet : (Uᵀ * M * U).det = M.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hd : U.det * U.det = 1 := by
        have := congrArg Matrix.det hU1
        rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      linear_combination M.det * hd
    rw [htr, hdet]
  have h1 : 0 ≤ rMinus (Uᵀ * M * U) := Real.sqrt_nonneg _
  have h2 : 0 ≤ rMinus M := Real.sqrt_nonneg _
  nlinarith

/-! ## Part 3: Two-by-two operator norm, Schur multiplier lemma, and Heinz midpoint convexity -/

noncomputable def opNorm2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (rPlus M + rMinus M) / 2

lemma opNorm2_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ opNorm2 M := by
  unfold opNorm2 rPlus rMinus
  positivity

lemma opNorm2_conj_orth (U M : Matrix (Fin 2) (Fin 2) ℝ)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) :
    opNorm2 (Uᵀ * M * U) = opNorm2 M := by
  unfold opNorm2
  rw [rPlus_conj_orth U M hU1 hU2, rMinus_conj_orth U M hU1 hU2]

lemma opNorm2_mul_orth_left (U M : Matrix (Fin 2) (Fin 2) ℝ) (hU : Uᵀ * U = 1) :
    opNorm2 (U * M) = opNorm2 M := by
  have hGram : (U * M)ᵀ * (U * M) = Mᵀ * M := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have hs1 := sv_exist (U * M)
  have hs2 := sv_exist M
  have hs1' : IsSingularValues M (opNorm2 (U * M)) |(rPlus (U * M) - rMinus (U * M)) / 2| := by
    refine ⟨hs1.1, hs1.2.1, ?_⟩
    rw [← hGram]
    exact hs1.2.2
  exact (sv_uniq M _ _ _ _ hs1' hs2).1

lemma opNorm2_mul_orth_right (M V : Matrix (Fin 2) (Fin 2) ℝ)
    (hV1 : V * Vᵀ = 1) (hV2 : Vᵀ * V = 1) :
    opNorm2 (M * V) = opNorm2 M := by
  have h1 : opNorm2 (Vᵀ * (M * V)) = opNorm2 (M * V) :=
    opNorm2_mul_orth_left Vᵀ (M * V) (by rwa [Matrix.transpose_transpose])
  rw [← h1, ← Matrix.mul_assoc]
  have h2 : opNorm2 (Vᵀ * M * V) = opNorm2 M := opNorm2_conj_orth V M hV1 hV2
  exact h2

lemma dotProduct_mulVec_sq_le_opNorm2 (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ) :
    |dotProduct x (M.mulVec y)| ≤
      opNorm2 M * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
  set s1 := opNorm2 M
  set s2 := |(rPlus M - rMinus M) / 2|
  have hs := sv_exist M
  set A := Mᵀ * M
  have htr : A 0 0 + A 1 1 = s1 ^ 2 + s2 ^ 2 := by
    have h1 := rPlus_sq_eq M
    have h2 := rMinus_sq_eq M
    rw [Matrix.trace_fin_two] at h1 h2
    have hsq : s2 ^ 2 = ((rPlus M - rMinus M) / 2) ^ 2 := sq_abs _
    dsimp only [A, s1, opNorm2]
    nlinarith
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = s1 ^ 2 * s2 ^ 2 := by
    have h1 := rPlus_sq_eq M
    have h2 := rMinus_sq_eq M
    have hsq : s2 ^ 2 = ((rPlus M - rMinus M) / 2) ^ 2 := sq_abs _
    have hdm : A.det = M.det ^ 2 := by
      dsimp only [A]
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [Matrix.det_fin_two] at hdm
    dsimp only [s1, opNorm2]
    nlinarith
  have hsym : A 0 1 = A 1 0 := by
    dsimp only [A]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  -- Show `dotProduct (M.mulVec y) (M.mulVec y) ≤ s1 ^ 2 * dotProduct y y`
  have hquad : dotProduct (M.mulVec y) (M.mulVec y) ≤ s1 ^ 2 * dotProduct y y := by
    have heq : dotProduct (M.mulVec y) (M.mulVec y) =
        A 0 0 * y 0 ^ 2 + 2 * A 0 1 * y 0 * y 1 + A 1 1 * y 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, Matrix.mul_apply,
        Matrix.transpose_apply]
      ring
    have hyy : dotProduct y y = y 0 ^ 2 + y 1 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two]
      ring
    rw [heq, hyy]
    set d0 := s1 ^ 2 - A 0 0
    set d1 := s1 ^ 2 - A 1 1
    have hd_sum : d0 + d1 = s1 ^ 2 - s2 ^ 2 := by linarith
    have hd_prod : d0 * d1 - A 0 1 ^ 2 = 0 := by
      have : A 0 1 * A 1 0 = A 0 1 ^ 2 := by rw [← hsym, sq]
      nlinarith
    have hd_sum_nn : 0 ≤ d0 + d1 := by
      have h1 : s2 ≤ s1 := hs.1
      have h2 : 0 ≤ s2 := hs.2.1
      nlinarith
    have hd0_nn : 0 ≤ d0 := by nlinarith [sq_nonneg (A 0 1)]
    have hd1_nn : 0 ≤ d1 := by nlinarith [sq_nonneg (A 0 1)]
    have hform : 0 ≤ d0 * y 0 ^ 2 - 2 * A 0 1 * y 0 * y 1 + d1 * y 1 ^ 2 := by
      by_cases h0 : d0 = 0
      · have hA01 : A 0 1 = 0 := by nlinarith [hd_prod]
        rw [h0, hA01]
        nlinarith [sq_nonneg (y 1)]
      · have h0pos : 0 < d0 := lt_of_le_of_ne hd0_nn (Ne.symm h0)
        have hmul : d0 * (d0 * y 0 ^ 2 - 2 * A 0 1 * y 0 * y 1 + d1 * y 1 ^ 2) =
            (d0 * y 0 - A 0 1 * y 1) ^ 2 := by
          linear_combination y 1 ^ 2 * hd_prod
        nlinarith [sq_nonneg (d0 * y 0 - A 0 1 * y 1)]
    linarith
  -- Cauchy-Schwarz for `Fin 2`
  have hcs : dotProduct x (M.mulVec y) ^ 2 ≤
      dotProduct x x * dotProduct (M.mulVec y) (M.mulVec y) := by
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 * (M.mulVec y) 1 - x 1 * (M.mulVec y) 0)]
  have hxx : 0 ≤ dotProduct x x := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hyy : 0 ≤ dotProduct y y := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hs1_nn : 0 ≤ s1 := opNorm2_nonneg M
  have hrhs_nn : 0 ≤ s1 * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
    positivity
  have hsq_le : |dotProduct x (M.mulVec y)| ^ 2 ≤
      (s1 * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) ^ 2 := by
    rw [sq_abs]
    have h1 : (s1 * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) ^ 2 =
        dotProduct x x * (s1 ^ 2 * dotProduct y y) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hxx, Real.sq_sqrt hyy]
      ring
    rw [h1]
    exact hcs.trans (mul_le_mul_of_nonneg_left hquad hxx)
  nlinarith [abs_nonneg (dotProduct x (M.mulVec y))]

lemma opNorm2_le_of_bilinear (M : Matrix (Fin 2) (Fin 2) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x y : Fin 2 → ℝ,
      |dotProduct x (M.mulVec y)| ≤ C * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) :
    opNorm2 M ≤ C := by
  set s1 := opNorm2 M
  set s2 := |(rPlus M - rMinus M) / 2|
  have hs := sv_exist M
  have hs1_nn : 0 ≤ s1 := opNorm2_nonneg M
  by_cases hs10 : s1 = 0
  · linarith
  have hs1_pos : 0 < s1 := lt_of_le_of_ne hs1_nn (Ne.symm hs10)
  set A := Mᵀ * M
  have htr : A 0 0 + A 1 1 = s1 ^ 2 + s2 ^ 2 := by
    have h1 := rPlus_sq_eq M
    have h2 := rMinus_sq_eq M
    rw [Matrix.trace_fin_two] at h1 h2
    have hsq : s2 ^ 2 = ((rPlus M - rMinus M) / 2) ^ 2 := sq_abs _
    dsimp only [A, s1, opNorm2]
    nlinarith
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = s1 ^ 2 * s2 ^ 2 := by
    have h1 := rPlus_sq_eq M
    have h2 := rMinus_sq_eq M
    have hsq : s2 ^ 2 = ((rPlus M - rMinus M) / 2) ^ 2 := sq_abs _
    have hdm : A.det = M.det ^ 2 := by
      dsimp only [A]
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [Matrix.det_fin_two] at hdm
    dsimp only [s1, opNorm2]
    nlinarith
  have hsym : A 0 1 = A 1 0 := by
    dsimp only [A]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  -- Produce a nonzero eigenvector `y` of `A` for eigenvalue `s1 ^ 2`
  have heig : ∃ y : Fin 2 → ℝ, 0 < dotProduct y y ∧
      dotProduct (M.mulVec y) (M.mulVec y) = s1 ^ 2 * dotProduct y y := by
    have hprod : (s1 ^ 2 - A 0 0) * (s1 ^ 2 - A 1 1) = A 0 1 ^ 2 := by
      have : A 0 1 * A 1 0 = A 0 1 ^ 2 := by rw [← hsym, sq]
      nlinarith
    by_cases h01 : A 0 1 = 0
    · have hcase : s1 ^ 2 = A 0 0 ∨ s1 ^ 2 = A 1 1 := by
        have : (s1 ^ 2 - A 0 0) * (s1 ^ 2 - A 1 1) = 0 := by rw [hprod, h01]; ring
        rcases mul_eq_zero.mp this with h0 | h1
        · left; linarith
        · right; linarith
      rcases hcase with h0 | h1
      · refine ⟨![1, 0], ?_, ?_⟩
        · simp [dotProduct, Fin.sum_univ_two]
        · have : dotProduct (M.mulVec ![1, 0]) (M.mulVec ![1, 0]) = A 0 0 := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, Matrix.mul_apply,
              Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
          rw [this]
          simp [dotProduct, Fin.sum_univ_two, h0]
      · refine ⟨![0, 1], ?_, ?_⟩
        · simp [dotProduct, Fin.sum_univ_two]
        · have : dotProduct (M.mulVec ![0, 1]) (M.mulVec ![0, 1]) = A 1 1 := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, Matrix.mul_apply,
              Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
          rw [this]
          simp [dotProduct, Fin.sum_univ_two, h1]
    · refine ⟨![A 0 1, s1 ^ 2 - A 0 0], ?_, ?_⟩
      · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        have : 0 < A 0 1 ^ 2 := sq_pos_of_ne_zero h01
        nlinarith [sq_nonneg (s1 ^ 2 - A 0 0)]
      · have heq : dotProduct (M.mulVec ![A 0 1, s1 ^ 2 - A 0 0])
            (M.mulVec ![A 0 1, s1 ^ 2 - A 0 0]) =
            A 0 0 * (A 0 1) ^ 2 + 2 * A 0 1 * A 0 1 * (s1 ^ 2 - A 0 0) +
              A 1 1 * (s1 ^ 2 - A 0 0) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [heq]
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -(s1 ^ 2 - A 0 0) * hprod
  obtain ⟨y, hy_pos, hy_eq⟩ := heig
  have hbound := h (M.mulVec y) y
  have hnn : 0 ≤ dotProduct (M.mulVec y) (M.mulVec y) := by
    rw [hy_eq]
    positivity
  rw [abs_of_nonneg hnn, hy_eq] at hbound
  have hsq1 : Real.sqrt (s1 ^ 2 * dotProduct y y) = s1 * Real.sqrt (dotProduct y y) := by
    rw [Real.sqrt_mul (sq_nonneg s1), Real.sqrt_sq hs1_nn]
  rw [hsq1] at hbound
  have hsq2 : C * (s1 * Real.sqrt (dotProduct y y)) * Real.sqrt (dotProduct y y) =
      C * s1 * dotProduct y y := by
    have : Real.sqrt (dotProduct y y) * Real.sqrt (dotProduct y y) = dotProduct y y :=
      Real.mul_self_sqrt (le_of_lt hy_pos)
    calc
      C * (s1 * Real.sqrt (dotProduct y y)) * Real.sqrt (dotProduct y y)
        = C * s1 * (Real.sqrt (dotProduct y y) * Real.sqrt (dotProduct y y)) := by ring
      _ = C * s1 * dotProduct y y := by rw [this]
  rw [hsq2] at hbound
  have hpos : 0 < s1 * dotProduct y y := mul_pos hs1_pos hy_pos
  nlinarith

lemma opNorm2_add_le (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    opNorm2 (M₁ + M₂) ≤ opNorm2 M₁ + opNorm2 M₂ := by
  apply opNorm2_le_of_bilinear _ _ (add_nonneg (opNorm2_nonneg M₁) (opNorm2_nonneg M₂))
  intro x y
  have h1 := dotProduct_mulVec_sq_le_opNorm2 M₁ x y
  have h2 := dotProduct_mulVec_sq_le_opNorm2 M₂ x y
  have hlin : dotProduct x ((M₁ + M₂).mulVec y) =
      dotProduct x (M₁.mulVec y) + dotProduct x (M₂.mulVec y) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [hlin]
  calc
    |dotProduct x (M₁.mulVec y) + dotProduct x (M₂.mulVec y)|
      ≤ |dotProduct x (M₁.mulVec y)| + |dotProduct x (M₂.mulVec y)| := abs_add_le _ _
    _ ≤ opNorm2 M₁ * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) +
          opNorm2 M₂ * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := add_le_add h1 h2
    _ = (opNorm2 M₁ + opNorm2 M₂) * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
        ring

lemma opNorm2_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    opNorm2 (c • M) = c * opNorm2 M := by
  have hrp : rPlus (c • M) = c * rPlus M := by
    unfold rPlus
    have : (c * M 0 0 + c * M 1 1) ^ 2 + (c * M 0 1 - c * M 1 0) ^ 2 =
        c ^ 2 * ((M 0 0 + M 1 1) ^ 2 + (M 0 1 - M 1 0) ^ 2) := by ring
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hrm : rMinus (c • M) = c * rMinus M := by
    unfold rMinus
    have : (c * M 0 0 - c * M 1 1) ^ 2 + (c * M 0 1 + c * M 1 0) ^ 2 =
        c ^ 2 * ((M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2) := by ring
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  unfold opNorm2
  rw [hrp, hrm]
  ring

/-- Elementary 2D factorization of the 2x2 Schur multiplier `c i j = 2 u_i v_j / (u_i^2 + v_j^2)`:
there exist vectors `α_i, β_j ∈ ℝ^2` with `‖α_i‖_2 ≤ 1`, `‖β_j‖_2 ≤ 1`, and `⟨α_i, β_j⟩ = c i j`. -/
lemma schur_factorization (u v : Fin 2 → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    ∃ (α β : Fin 2 → Fin 2 → ℝ),
      (∀ i, α i 0 ^ 2 + α i 1 ^ 2 ≤ 1) ∧
      (∀ j, β j 0 ^ 2 + β j 1 ^ 2 ≤ 1) ∧
      (∀ i j, α i 0 * β j 0 + α i 1 * β j 1 = 2 * u i * v j / (u i ^ 2 + v j ^ 2)) := by
  by_cases heq : u 0 = u 1
  · refine ⟨fun _ => ![1, 0], fun j => ![2 * u 0 * v j / (u 0 ^ 2 + v j ^ 2), 0], ?_, ?_, ?_⟩
    · intro _; norm_num
    · intro j
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hden : 0 < u 0 ^ 2 + v j ^ 2 := add_pos (sq_pos_of_pos (hu 0)) (sq_pos_of_pos (hv j))
      have hnum : 2 * u 0 * v j ≤ u 0 ^ 2 + v j ^ 2 := by nlinarith [sq_nonneg (u 0 - v j)]
      have hnn : 0 ≤ 2 * u 0 * v j / (u 0 ^ 2 + v j ^ 2) :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hu 0))) (le_of_lt (hv j)))
          (le_of_lt hden)
      have hle : 2 * u 0 * v j / (u 0 ^ 2 + v j ^ 2) ≤ 1 := (div_le_one hden).mpr hnum
      nlinarith
    · intro i j
      fin_cases i
      · simp
      · simp [heq]
  · set cg := 2 * u 0 * u 1 / (u 0 ^ 2 + u 1 ^ 2)
    set sg := (u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + u 1 ^ 2)
    have hdu : 0 < u 0 ^ 2 + u 1 ^ 2 := add_pos (sq_pos_of_pos (hu 0)) (sq_pos_of_pos (hu 1))
    have hsg_ne : sg ≠ 0 := by
      dsimp only [sg]
      apply div_ne_zero _ (ne_of_gt hdu)
      intro h0
      have hsq : u 0 ^ 2 = u 1 ^ 2 := sub_eq_zero.mp h0
      have : (u 0 - u 1) * (u 0 + u 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with hsub | hadd
      · exact heq (sub_eq_zero.mp hsub)
      · linarith [hu 0, hu 1]
    have hcs_sq : cg ^ 2 + sg ^ 2 = 1 := by
      dsimp only [cg, sg]
      field_simp [ne_of_gt hdu]
      ring
    set c : Fin 2 → Fin 2 → ℝ := fun i j => 2 * u i * v j / (u i ^ 2 + v j ^ 2)
    refine ⟨![![1, 0], ![cg, sg]], fun j => ![c 0 j, (c 1 j - c 0 j * cg) / sg], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · norm_num
      · simpa using le_of_eq hcs_sq
    · intro j
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hd0 : 0 < u 0 ^ 2 + v j ^ 2 := add_pos (sq_pos_of_pos (hu 0)) (sq_pos_of_pos (hv j))
      have hd1 : 0 < u 1 ^ 2 + v j ^ 2 := add_pos (sq_pos_of_pos (hu 1)) (sq_pos_of_pos (hv j))
      have hsg_sq_pos : 0 < sg ^ 2 := sq_pos_of_ne_zero hsg_ne
      -- Equivalent to `c0^2 * sg^2 + (c1 - c0 * cg)^2 ≤ sg^2`
      have hkey : c 0 j ^ 2 * sg ^ 2 + (c 1 j - c 0 j * cg) ^ 2 ≤ sg ^ 2 := by
        have h1 : sg ^ 2 - c 0 j ^ 2 * sg ^ 2 - (c 1 j - c 0 j * cg) ^ 2 =
            (1 - c 0 j ^ 2) * (1 - c 1 j ^ 2) - (cg - c 0 j * c 1 j) ^ 2 := by
          linear_combination (1 - c 0 j ^ 2) * hcs_sq
        have h1c0 : 1 - c 0 j ^ 2 = ((u 0 ^ 2 - v j ^ 2) / (u 0 ^ 2 + v j ^ 2)) ^ 2 := by
          dsimp only [c]
          field_simp [ne_of_gt hd0]
          ring
        have h1c1 : 1 - c 1 j ^ 2 = ((u 1 ^ 2 - v j ^ 2) / (u 1 ^ 2 + v j ^ 2)) ^ 2 := by
          dsimp only [c]
          field_simp [ne_of_gt hd1]
          ring
        have hdiff : cg - c 0 j * c 1 j =
            cg * ((u 0 ^ 2 - v j ^ 2) / (u 0 ^ 2 + v j ^ 2)) *
              ((u 1 ^ 2 - v j ^ 2) / (u 1 ^ 2 + v j ^ 2)) := by
          dsimp only [c, cg]
          field_simp [ne_of_gt hdu, ne_of_gt hd0, ne_of_gt hd1]
          ring
        have hcg_le : cg ^ 2 ≤ 1 := by nlinarith [hcs_sq, sq_nonneg sg]
        have hfac : (1 - c 0 j ^ 2) * (1 - c 1 j ^ 2) - (cg - c 0 j * c 1 j) ^ 2 =
            (1 - cg ^ 2) * (((u 0 ^ 2 - v j ^ 2) / (u 0 ^ 2 + v j ^ 2)) *
              ((u 1 ^ 2 - v j ^ 2) / (u 1 ^ 2 + v j ^ 2))) ^ 2 := by
          rw [h1c0, h1c1, hdiff]
          ring
        have hnn : 0 ≤ (1 - c 0 j ^ 2) * (1 - c 1 j ^ 2) - (cg - c 0 j * c 1 j) ^ 2 := by
          rw [hfac]
          exact mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      have hdiv : c 0 j ^ 2 + ((c 1 j - c 0 j * cg) / sg) ^ 2 =
          (c 0 j ^ 2 * sg ^ 2 + (c 1 j - c 0 j * cg) ^ 2) / sg ^ 2 := by
        field_simp [hsg_ne]
      rw [hdiv]
      exact (div_le_one hsg_sq_pos).mpr hkey
    · intro i j
      fin_cases i
      · simp [c]
      · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hsg_ne]
        simp [c]

/-- 2x2 Schur multiplier bound: `2 * opNorm2 (D_u * X * D_v) ≤ opNorm2 (D_{u^2} * X + X * D_{v^2})`
for positive diagonal entries `u_i, v_j > 0`. -/
lemma opNorm2_schur_midpoint (u v : Fin 2 → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    2 * opNorm2 (diagonal u * X * diagonal v) ≤
      opNorm2 (diagonal (fun i => u i ^ 2) * X + X * diagonal (fun j => v j ^ 2)) := by
  set Y := diagonal (fun i => u i ^ 2) * X + X * diagonal (fun j => v j ^ 2)
  set Z := (2 : ℝ) • (diagonal u * X * diagonal v)
  have hZ_eq : opNorm2 Z = 2 * opNorm2 (diagonal u * X * diagonal v) :=
    opNorm2_smul_nonneg (by norm_num) _
  rw [← hZ_eq]
  obtain ⟨α, β, hα, hβ, hαβ⟩ := schur_factorization u v hu hv
  have hZ_entry : ∀ i j, Z i j = (α i 0 * β j 0 + α i 1 * β j 1) * Y i j := by
    intro i j
    rw [hαβ i j]
    simp only [Z, Y, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    have hden : u i ^ 2 + v j ^ 2 ≠ 0 :=
      ne_of_gt (add_pos (sq_pos_of_pos (hu i)) (sq_pos_of_pos (hv j)))
    field_simp [hden]
  apply opNorm2_le_of_bilinear Z (opNorm2 Y) (opNorm2_nonneg Y)
  intro x y
  let x0 : Fin 2 → ℝ := fun i => x i * α i 0
  let x1 : Fin 2 → ℝ := fun i => x i * α i 1
  let y0 : Fin 2 → ℝ := fun j => y j * β j 0
  let y1 : Fin 2 → ℝ := fun j => y j * β j 1
  have hdecomp : dotProduct x (Z.mulVec y) =
      dotProduct x0 (Y.mulVec y0) + dotProduct x1 (Y.mulVec y1) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hZ_entry, x0, x1, y0, y1]
    ring
  have hb0 := dotProduct_mulVec_sq_le_opNorm2 Y x0 y0
  have hb1 := dotProduct_mulVec_sq_le_opNorm2 Y x1 y1
  have hsum_x : dotProduct x0 x0 + dotProduct x1 x1 ≤ dotProduct x x := by
    simp only [dotProduct, Fin.sum_univ_two, x0, x1]
    have h0 := hα 0
    have h1 := hα 1
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hsum_y : dotProduct y0 y0 + dotProduct y1 y1 ≤ dotProduct y y := by
    simp only [dotProduct, Fin.sum_univ_two, y0, y1]
    have h0 := hβ 0
    have h1 := hβ 1
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hxx0 : 0 ≤ dotProduct x0 x0 := by
    simp only [dotProduct, Fin.sum_univ_two]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hxx1 : 0 ≤ dotProduct x1 x1 := by
    simp only [dotProduct, Fin.sum_univ_two]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hyy0 : 0 ≤ dotProduct y0 y0 := by
    simp only [dotProduct, Fin.sum_univ_two]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hyy1 : 0 ≤ dotProduct y1 y1 := by
    simp only [dotProduct, Fin.sum_univ_two]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  -- Two-term Cauchy-Schwarz
  have hcs2 : Real.sqrt (dotProduct x0 x0) * Real.sqrt (dotProduct y0 y0) +
      Real.sqrt (dotProduct x1 x1) * Real.sqrt (dotProduct y1 y1) ≤
      Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
    have hsq : (Real.sqrt (dotProduct x0 x0) * Real.sqrt (dotProduct y0 y0) +
        Real.sqrt (dotProduct x1 x1) * Real.sqrt (dotProduct y1 y1)) ^ 2 ≤
        (Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) ^ 2 := by
      have h1 : (Real.sqrt (dotProduct x0 x0) * Real.sqrt (dotProduct y0 y0) +
          Real.sqrt (dotProduct x1 x1) * Real.sqrt (dotProduct y1 y1)) ^ 2 ≤
          (dotProduct x0 x0 + dotProduct x1 x1) * (dotProduct y0 y0 + dotProduct y1 y1) := by
        have hsq_nn := sq_nonneg (Real.sqrt (dotProduct x0 x0) * Real.sqrt (dotProduct y1 y1) -
          Real.sqrt (dotProduct x1 x1) * Real.sqrt (dotProduct y0 y0))
        have hx0s : Real.sqrt (dotProduct x0 x0) ^ 2 = dotProduct x0 x0 := Real.sq_sqrt hxx0
        have hx1s : Real.sqrt (dotProduct x1 x1) ^ 2 = dotProduct x1 x1 := Real.sq_sqrt hxx1
        have hy0s : Real.sqrt (dotProduct y0 y0) ^ 2 = dotProduct y0 y0 := Real.sq_sqrt hyy0
        have hy1s : Real.sqrt (dotProduct y1 y1) ^ 2 = dotProduct y1 y1 := Real.sq_sqrt hyy1
        nlinarith
      have h2 : (dotProduct x0 x0 + dotProduct x1 x1) * (dotProduct y0 y0 + dotProduct y1 y1) ≤
          dotProduct x x * dotProduct y y :=
        mul_le_mul hsum_x hsum_y (add_nonneg hyy0 hyy1) (le_trans (add_nonneg hxx0 hxx1) hsum_x)
      have h3 : (Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) ^ 2 =
          dotProduct x x * dotProduct y y := by
        rw [mul_pow, Real.sq_sqrt (le_trans (add_nonneg hxx0 hxx1) hsum_x),
          Real.sq_sqrt (le_trans (add_nonneg hyy0 hyy1) hsum_y)]
      linarith
    have hnn_l : 0 ≤ Real.sqrt (dotProduct x0 x0) * Real.sqrt (dotProduct y0 y0) +
        Real.sqrt (dotProduct x1 x1) * Real.sqrt (dotProduct y1 y1) := by positivity
    have hnn_r : 0 ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by positivity
    nlinarith
  rw [hdecomp]
  calc
    |dotProduct x0 (Y.mulVec y0) + dotProduct x1 (Y.mulVec y1)|
      ≤ |dotProduct x0 (Y.mulVec y0)| + |dotProduct x1 (Y.mulVec y1)| := abs_add_le _ _
    _ ≤ opNorm2 Y * Real.sqrt (dotProduct x0 x0) * Real.sqrt (dotProduct y0 y0) +
          opNorm2 Y * Real.sqrt (dotProduct x1 x1) * Real.sqrt (dotProduct y1 y1) :=
        add_le_add hb0 hb1
    _ = opNorm2 Y * (Real.sqrt (dotProduct x0 x0) * Real.sqrt (dotProduct y0 y0) +
          Real.sqrt (dotProduct x1 x1) * Real.sqrt (dotProduct y1 y1)) := by ring
    _ ≤ opNorm2 Y * (Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) :=
        mul_le_mul_of_nonneg_left hcs2 (opNorm2_nonneg Y)
    _ = opNorm2 Y * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by ring

/-- Ordinary Heinz operator-norm inequality for 2x2 positive definite matrices `A = diag(a)` and
`B = Q * diag(b) * Qᵀ` (`a_i, b_j > 0`) and `θ ∈ [0, 1]`. -/
lemma heinz_opNorm2_pos (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let Ap (r : ℝ) := diagonal (fun i => a i ^ r)
    let Bp (r : ℝ) := Q * diagonal (fun j => b j ^ r) * Qᵀ
    opNorm2 (Ap θ * Bp (1 - θ) + Ap (1 - θ) * Bp θ) ≤ opNorm2 (Ap 1 + Bp 1) := by
  intro Ap Bp
  let f : ℝ → ℝ := fun r => opNorm2 (Ap r * Bp (1 - r) + Ap (1 - r) * Bp r)
  have hAp_mul : ∀ r s, Ap r * Ap s = Ap (r + s) := by
    intro r s
    dsimp only [Ap]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    exact (Real.rpow_add (ha i) r s).symm
  have hBp_mul : ∀ r s, Bp r * Bp s = Bp (r + s) := by
    intro r s
    dsimp only [Bp]
    have hdiag : diagonal (fun j => b j ^ r) * diagonal (fun j => b j ^ s) =
        diagonal (fun j => b j ^ (r + s)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext j
      exact (Real.rpow_add (hb j) r s).symm
    calc
      (Q * diagonal (fun j => b j ^ r) * Qᵀ) * (Q * diagonal (fun j => b j ^ s) * Qᵀ)
        = Q * diagonal (fun j => b j ^ r) * (Qᵀ * Q) * diagonal (fun j => b j ^ s) * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (diagonal (fun j => b j ^ r) * diagonal (fun j => b j ^ s)) * Qᵀ := by
            rw [hQ2, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Q * diagonal (fun j => b j ^ (r + s)) * Qᵀ := by
            rw [hdiag]
  -- Midpoint convexity for `0 ≤ r ≤ s ≤ 1`
  have hmid : ∀ r s : ℝ, r ≤ s → f ((r + s) / 2) ≤ (f r + f s) / 2 := by
    intro r s hrs
    set d := (s - r) / 2
    set u : Fin 2 → ℝ := fun i => a i ^ d
    set v : Fin 2 → ℝ := fun j => b j ^ d
    have hu : ∀ i, 0 < u i := fun i => Real.rpow_pos_of_pos (ha i) d
    have hv : ∀ j, 0 < v j := fun j => Real.rpow_pos_of_pos (hb j) d
    have hu2 : diagonal (fun i => u i ^ 2) = Ap (s - r) := by
      dsimp only [u, Ap]
      congr 1; ext i
      rw [sq, ← Real.rpow_add (ha i)]
      congr 1; ring
    have hv2 : diagonal (fun j => v j ^ 2) = diagonal (fun j => b j ^ (s - r)) := by
      dsimp only [v]
      congr 1; ext j
      rw [sq, ← Real.rpow_add (hb j)]
      congr 1; ring
    set X0 := Ap r * Bp (1 - s) + Ap (1 - s) * Bp r
    have hLHS : Ap ((r + s) / 2) * Bp (1 - (r + s) / 2) +
        Ap (1 - (r + s) / 2) * Bp ((r + s) / 2) =
        diagonal u * X0 * (Q * diagonal v * Qᵀ) := by
      have h1 : Ap d = diagonal u := rfl
      have h2 : Bp d = Q * diagonal v * Qᵀ := rfl
      rw [← h1, ← h2]
      dsimp only [X0]
      rw [Matrix.mul_add, Matrix.add_mul]
      have hl : Ap d * (Ap r * Bp (1 - s)) * Bp d =
          Ap ((r + s) / 2) * Bp (1 - (r + s) / 2) := by
        rw [← Matrix.mul_assoc (Ap d), hAp_mul, Matrix.mul_assoc, hBp_mul]
        congr 2 <;> dsimp only [d] <;> ring
      have hr : Ap d * (Ap (1 - s) * Bp r) * Bp d =
          Ap (1 - (r + s) / 2) * Bp ((r + s) / 2) := by
        rw [← Matrix.mul_assoc (Ap d), hAp_mul, Matrix.mul_assoc, hBp_mul]
        congr 2 <;> dsimp only [d] <;> ring
      rw [hl, hr]
    have hRHS : (Ap r * Bp (1 - r) + Ap (1 - r) * Bp r) +
        (Ap s * Bp (1 - s) + Ap (1 - s) * Bp s) =
        Ap (s - r) * X0 + X0 * Bp (s - r) := by
      dsimp only [X0]
      rw [Matrix.mul_add, Matrix.add_mul]
      have t1 : Ap (s - r) * (Ap r * Bp (1 - s)) = Ap s * Bp (1 - s) := by
        rw [← Matrix.mul_assoc, hAp_mul]; congr 2; ring
      have t2 : Ap (s - r) * (Ap (1 - s) * Bp r) = Ap (1 - r) * Bp r := by
        rw [← Matrix.mul_assoc, hAp_mul]; congr 2; ring
      have t3 : (Ap r * Bp (1 - s)) * Bp (s - r) = Ap r * Bp (1 - r) := by
        rw [Matrix.mul_assoc, hBp_mul]; congr 2; ring
      have t4 : (Ap (1 - s) * Bp r) * Bp (s - r) = Ap (1 - s) * Bp s := by
        rw [Matrix.mul_assoc, hBp_mul]; congr 2; ring
      rw [t1, t2, t3, t4]
      abel
    have hschur := opNorm2_schur_midpoint u v hu hv (X0 * Q)
    have hL : opNorm2 (diagonal u * (X0 * Q) * diagonal v) = f ((r + s) / 2) := by
      dsimp only [f]
      rw [hLHS, ← opNorm2_mul_orth_right (diagonal u * (X0 * Q) * diagonal v) Qᵀ
        (by rwa [Matrix.transpose_transpose]) (by rwa [Matrix.transpose_transpose])]
      simp only [Matrix.mul_assoc]
    have hR : opNorm2 (diagonal (fun i => u i ^ 2) * (X0 * Q) +
        (X0 * Q) * diagonal (fun j => v j ^ 2)) =
        opNorm2 (Ap (s - r) * X0 + X0 * Bp (s - r)) := by
      rw [hu2, hv2, ← opNorm2_mul_orth_right _ Qᵀ
        (by rwa [Matrix.transpose_transpose]) (by rwa [Matrix.transpose_transpose])]
      rw [Matrix.add_mul]
      have h1 : Ap (s - r) * (X0 * Q) * Qᵀ = Ap (s - r) * X0 := by
        simp only [Matrix.mul_assoc, hQ1, Matrix.mul_one]
      have h2 : X0 * Q * diagonal (fun j => b j ^ (s - r)) * Qᵀ = X0 * Bp (s - r) := by
        simp only [Bp, Matrix.mul_assoc]
      rw [h1, h2]
    rw [hL, hR, ← hRHS] at hschur
    have htri := opNorm2_add_le (Ap r * Bp (1 - r) + Ap (1 - r) * Bp r)
      (Ap s * Bp (1 - s) + Ap (1 - s) * Bp s)
    linarith
  have hf0 : f 0 = opNorm2 (Ap 1 + Bp 1) := by
    dsimp only [f, Ap, Bp]
    have hA0 : diagonal (fun i => a i ^ (0 : ℝ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hB0 : Q * diagonal (fun j => b j ^ (0 : ℝ)) * Qᵀ = 1 := by
      have : diagonal (fun j => b j ^ (0 : ℝ)) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [this, Matrix.mul_one, hQ1]
    simp only [sub_zero, hA0, hB0, Matrix.one_mul, Matrix.mul_one, add_comm]
  have hf1 : f 1 = opNorm2 (Ap 1 + Bp 1) := by
    dsimp only [f, Ap, Bp]
    have hA0 : diagonal (fun i => a i ^ (0 : ℝ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hB0 : Q * diagonal (fun j => b j ^ (0 : ℝ)) * Qᵀ = 1 := by
      have : diagonal (fun j => b j ^ (0 : ℝ)) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [this, Matrix.mul_one, hQ1]
    simp only [sub_self, hA0, hB0, Matrix.one_mul, Matrix.mul_one]
  -- Dyadic induction on `m`
  have hdyad : ∀ (m : ℕ) (k : ℕ), k ≤ 2 ^ m → f ((k : ℝ) / (2 ^ m : ℝ)) ≤ opNorm2 (Ap 1 + Bp 1) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      interval_cases k
      · simpa using le_of_eq hf0
      · simpa using le_of_eq hf1
    | succ m ih =>
      intro k hk
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · have hj : j ≤ 2 ^ m := by omega
        have heq : ((2 * j : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ) = (j : ℝ) / (2 ^ m : ℝ) := by
          push_cast; ring
        rw [heq]
        exact ih j hj
      · have hj1 : j ≤ 2 ^ m := by omega
        have hj2 : j + 1 ≤ 2 ^ m := by omega
        have heq : ((2 * j + 1 : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ) =
            ((j : ℝ) / (2 ^ m : ℝ) + ((j + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) / 2 := by
          push_cast; ring
        rw [heq]
        have hle : (j : ℝ) / (2 ^ m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.le_succ j
        have hm := hmid _ _ hle
        linarith [ih j hj1, ih (j + 1) hj2]
  -- Continuity of `f` on `ℝ` (all `a i, b j > 0`)
  have hf_cont : Continuous f := by
    have ha0 : a 0 ≠ 0 := ne_of_gt (ha 0)
    have ha1 : a 1 ≠ 0 := ne_of_gt (ha 1)
    have hb0 : b 0 ≠ 0 := ne_of_gt (hb 0)
    have hb1 : b 1 ≠ 0 := ne_of_gt (hb 1)
    have hM_cont : ∀ i j, Continuous (fun r : ℝ => (Ap r * Bp (1 - r) + Ap (1 - r) * Bp r) i j) := by
      intro i j
      dsimp only [Ap, Bp]
      fin_cases i <;> fin_cases j <;>
      · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
          Fin.sum_univ_two]
        fun_prop (disch := intro _; first | exact ha0 | exact ha1 | exact hb0 | exact hb1)
    have hrp_cont : Continuous (fun r : ℝ => rPlus (Ap r * Bp (1 - r) + Ap (1 - r) * Bp r)) := by
      unfold rPlus
      exact Continuous.sqrt
        ((((hM_cont 0 0).add (hM_cont 1 1)).pow 2).add (((hM_cont 0 1).sub (hM_cont 1 0)).pow 2))
    have hrm_cont : Continuous (fun r : ℝ => rMinus (Ap r * Bp (1 - r) + Ap (1 - r) * Bp r)) := by
      unfold rMinus
      exact Continuous.sqrt
        ((((hM_cont 0 0).sub (hM_cont 1 1)).pow 2).add (((hM_cont 0 1).add (hM_cont 1 0)).pow 2))
    unfold f opNorm2
    exact (hrp_cont.add hrm_cont).div_const 2
  -- Approximate `θ ∈ [0, 1]` by `⌊θ * 2^m⌋ / 2^m`
  let seq : ℕ → ℝ := fun m => (Nat.floor (θ * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ)
  have hseq_le : ∀ m, f (seq m) ≤ opNorm2 (Ap 1 + Bp 1) := by
    intro m
    apply hdyad m (Nat.floor (θ * (2 ^ m : ℝ)))
    exact Nat.floor_le_of_le (by
      calc θ * (2 ^ m : ℝ) ≤ 1 * (2 ^ m : ℝ) := mul_le_mul_of_nonneg_right hθ1 (by positivity)
        _ = ((2 ^ m : ℕ) : ℝ) := by simp)
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds θ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hfl1 : (Nat.floor (θ * (2 ^ m : ℝ)) : ℝ) ≤ θ * (2 ^ m : ℝ) :=
      Nat.floor_le (mul_nonneg hθ0 (le_of_lt h2m_pos))
    have hfl2 : θ * (2 ^ m : ℝ) - 1 < (Nat.floor (θ * (2 ^ m : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one (θ * (2 ^ m : ℝ))]
    have hsub1 : seq m ≤ θ := (div_le_iff₀ h2m_pos).mpr hfl1
    have hsub2 : θ - 1 / (2 ^ m : ℝ) < seq m := by
      dsimp only [seq]
      rw [lt_div_iff₀ h2m_pos]
      have : (θ - 1 / (2 ^ m : ℝ)) * (2 ^ m : ℝ) = θ * (2 ^ m : ℝ) - 1 := by
        field_simp [ne_of_gt h2m_pos]
      linarith
    have h2m_ge : (N : ℝ) < (2 ^ m : ℝ) := by
      have hm1 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm2 : (m : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
      linarith
    have hinv : 1 / (2 ^ m : ℝ) < ε := by
      rw [div_lt_iff₀ h2m_pos]
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  exact le_of_tendsto (hf_cont.continuousAt.tendsto.comp hseq_tendsto)
    (Filter.Eventually.of_forall hseq_le)

/-! ## Part 4: Full 2x2 Crossed-Heinz inequalities (Conjuncts 2 and 3) -/

lemma scalar_young_crossed {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) (hq : 0 < q) :
    x ^ p * y ^ q + x ^ q * y ^ p ≤ x ^ (p + q) + y ^ (p + q) := by
  have hmono : 0 ≤ (x ^ p - y ^ p) * (x ^ q - y ^ q) := by
    rcases le_total x y with hxy | hyx
    · have hp' : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx hxy (le_of_lt hp)
      have hq' : x ^ q ≤ y ^ q := Real.rpow_le_rpow hx hxy (le_of_lt hq)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hp' : y ^ p ≤ x ^ p := Real.rpow_le_rpow hy hyx (le_of_lt hp)
      have hq' : y ^ q ≤ x ^ q := Real.rpow_le_rpow hy hyx (le_of_lt hq)
      exact mul_nonneg (by linarith) (by linarith)
  have hxpow : x ^ p * x ^ q = x ^ (p + q) := (Real.rpow_add' hx (by linarith)).symm
  have hypow : y ^ p * y ^ q = y ^ (p + q) := (Real.rpow_add' hy (by linarith)).symm
  linarith

set_option maxHeartbeats 800000 in
/-- Core 2x2 diagonalized crossed-Heinz inequalities for `A = diag(a)` and `B = Q * diag(b) * Qᵀ`. -/
lemma crossed_heinz_fin_two_diag (a b : Fin 2 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let Ap (r : ℝ) := diagonal (fun i => a i ^ r)
    let Bp (r : ℝ) := Q * diagonal (fun j => b j ^ r) * Qᵀ
    let M := Ap p * Bp q + Bp p * Ap q
    let N := Ap (p + q) + Bp (p + q)
    (rPlus M + rMinus M) / 2 ≤ (rPlus N + rMinus N) / 2 ∧
    max (rPlus M) (rMinus M) ≤ max (rPlus N) (rMinus N) ∧
    frobNormSq M ≤ frobNormSq N := by
  intro Ap Bp M N
  -- Orthogonal relations for `Q`
  have hQ00 : Q 0 0 ^ 2 + Q 0 1 ^ 2 = 1 := by
    have := congrFun (congrFun hQ1 0) 0
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using this
  have hQ11 : Q 1 0 ^ 2 + Q 1 1 ^ 2 = 1 := by
    have := congrFun (congrFun hQ1 1) 1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using this
  have hQ01 : Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1 = 0 := by
    have := congrFun (congrFun hQ1 0) 1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using this
  have hQcol0 : Q 0 0 ^ 2 + Q 1 0 ^ 2 = 1 := by
    have := congrFun (congrFun hQ2 0) 0
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using this
  set t := Q 0 0 ^ 2
  set w := Q 0 0 * Q 1 0
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg (Q 0 1)]
  have hQ01_sq : Q 0 1 ^ 2 = 1 - t := by linarith
  have hQ10_sq : Q 1 0 ^ 2 = 1 - t := by linarith
  have hQ11_sq : Q 1 1 ^ 2 = t := by linarith
  have hw_sq : w ^ 2 = t * (1 - t) := by
    dsimp only [w]
    nlinarith [hQ10_sq]
  have hw_neg : Q 0 1 * Q 1 1 = -w := by linarith
  -- Explicit entries of `Bp r`
  have hBp_entries : ∀ r, Bp r 0 0 = t * b 0 ^ r + (1 - t) * b 1 ^ r ∧
      Bp r 1 1 = (1 - t) * b 0 ^ r + t * b 1 ^ r ∧
      Bp r 0 1 = w * (b 0 ^ r - b 1 ^ r) ∧
      Bp r 1 0 = w * (b 0 ^ r - b 1 ^ r) := by
    intro r
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Bp, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, ite_true, ite_false, Fin.isValue, zero_ne_one,
        one_ne_zero, mul_zero, add_zero, zero_add]
      dsimp only [t]
      linear_combination b 1 ^ r * hQ01_sq
    · simp only [Bp, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, ite_true, ite_false, Fin.isValue, zero_ne_one,
        one_ne_zero, mul_zero, add_zero, zero_add]
      linear_combination b 0 ^ r * hQ10_sq + b 1 ^ r * hQ11_sq
    · simp only [Bp, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, ite_true, ite_false, Fin.isValue, zero_ne_one,
        one_ne_zero, mul_zero, add_zero, zero_add]
      dsimp only [w]
      linear_combination b 1 ^ r * hw_neg
    · simp only [Bp, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, ite_true, ite_false, Fin.isValue, zero_ne_one,
        one_ne_zero, mul_zero, add_zero, zero_add]
      dsimp only [w]
      linear_combination b 1 ^ r * hw_neg
  -- Compare `M` with ordinary Heinz matrix `H = Ap p * Bp q + Ap q * Bp p`
  set H := Ap p * Bp q + Ap q * Bp p
  have hM00 : M 0 0 = H 0 0 := by
    simp only [M, H, Ap, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hM11 : M 1 1 = H 1 1 := by
    simp only [M, H, Ap, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hM_sum : M 0 1 + M 1 0 = H 0 1 + H 1 0 := by
    obtain ⟨_, _, hq01, hq10⟩ := hBp_entries q
    obtain ⟨_, _, hp01, hp10⟩ := hBp_entries p
    simp only [M, H, Ap, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      hq01, hq10, hp01, hp10]
    ring
  have hrMinus_eq : rMinus M = rMinus H := by
    unfold rMinus
    rw [hM00, hM11, hM_sum]
  have hrPlus_le : rPlus M ≤ rPlus H := by
    unfold rPlus
    apply Real.sqrt_le_sqrt
    rw [hM00, hM11]
    have hdiff_sq : (M 0 1 - M 1 0) ^ 2 ≤ (H 0 1 - H 1 0) ^ 2 := by
      obtain ⟨_, _, hq01, hq10⟩ := hBp_entries q
      obtain ⟨_, _, hp01, hp10⟩ := hBp_entries p
      have hMdiff : M 0 1 - M 1 0 =
          w * ((a 0 ^ p - a 1 ^ p) * (b 0 ^ q - b 1 ^ q) -
            (a 0 ^ q - a 1 ^ q) * (b 0 ^ p - b 1 ^ p)) := by
        simp only [M, Ap, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          hq01, hq10, hp01, hp10]
        ring
      have hHdiff : H 0 1 - H 1 0 =
          w * ((a 0 ^ p - a 1 ^ p) * (b 0 ^ q - b 1 ^ q) +
            (a 0 ^ q - a 1 ^ q) * (b 0 ^ p - b 1 ^ p)) := by
        simp only [H, Ap, Matrix.add_apply, Matrix.diagonal_mul,
          hq01, hq10, hp01, hp10]
        ring
      have ha_mono : 0 ≤ (a 0 ^ p - a 1 ^ p) * (a 0 ^ q - a 1 ^ q) := by
        rcases le_total (a 0) (a 1) with hle | hle
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (Real.rpow_le_rpow (ha 0) hle (le_of_lt hp)))
            (sub_nonpos.mpr (Real.rpow_le_rpow (ha 0) hle (le_of_lt hq)))
        · exact mul_nonneg
            (sub_nonneg.mpr (Real.rpow_le_rpow (ha 1) hle (le_of_lt hp)))
            (sub_nonneg.mpr (Real.rpow_le_rpow (ha 1) hle (le_of_lt hq)))
      have hb_mono : 0 ≤ (b 0 ^ q - b 1 ^ q) * (b 0 ^ p - b 1 ^ p) := by
        rcases le_total (b 0) (b 1) with hle | hle
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (Real.rpow_le_rpow (hb 0) hle (le_of_lt hq)))
            (sub_nonpos.mpr (Real.rpow_le_rpow (hb 0) hle (le_of_lt hp)))
        · exact mul_nonneg
            (sub_nonneg.mpr (Real.rpow_le_rpow (hb 1) hle (le_of_lt hq)))
            (sub_nonneg.mpr (Real.rpow_le_rpow (hb 1) hle (le_of_lt hp)))
      have huv : 0 ≤ ((a 0 ^ p - a 1 ^ p) * (b 0 ^ q - b 1 ^ q)) *
          ((a 0 ^ q - a 1 ^ q) * (b 0 ^ p - b 1 ^ p)) := by
        have : ((a 0 ^ p - a 1 ^ p) * (b 0 ^ q - b 1 ^ q)) *
            ((a 0 ^ q - a 1 ^ q) * (b 0 ^ p - b 1 ^ p)) =
            ((a 0 ^ p - a 1 ^ p) * (a 0 ^ q - a 1 ^ q)) *
            ((b 0 ^ q - b 1 ^ q) * (b 0 ^ p - b 1 ^ p)) := by ring
        rw [this]
        exact mul_nonneg ha_mono hb_mono
      have hle : ((a 0 ^ p - a 1 ^ p) * (b 0 ^ q - b 1 ^ q) -
          (a 0 ^ q - a 1 ^ q) * (b 0 ^ p - b 1 ^ p)) ^ 2 ≤
          ((a 0 ^ p - a 1 ^ p) * (b 0 ^ q - b 1 ^ q) +
          (a 0 ^ q - a 1 ^ q) * (b 0 ^ p - b 1 ^ p)) ^ 2 := by
        have hdiff_id : ((a 0 ^ p - a 1 ^ p) * (b 0 ^ q - b 1 ^ q) +
            (a 0 ^ q - a 1 ^ q) * (b 0 ^ p - b 1 ^ p)) ^ 2 -
            ((a 0 ^ p - a 1 ^ p) * (b 0 ^ q - b 1 ^ q) -
            (a 0 ^ q - a 1 ^ q) * (b 0 ^ p - b 1 ^ p)) ^ 2 =
            4 * (((a 0 ^ p - a 1 ^ p) * (b 0 ^ q - b 1 ^ q)) *
              ((a 0 ^ q - a 1 ^ q) * (b 0 ^ p - b 1 ^ p))) := by ring
        linarith
      rw [hMdiff, hHdiff]
      simpa only [mul_pow] using mul_le_mul_of_nonneg_left hle (sq_nonneg w)
    linarith
  -- Young bounds on the four paired sums
  set x1 := a 0 ^ p * b 0 ^ q + a 0 ^ q * b 0 ^ p
  set y1 := a 1 ^ p * b 1 ^ q + a 1 ^ q * b 1 ^ p
  set x0 := a 0 ^ p * b 1 ^ q + a 0 ^ q * b 1 ^ p
  set y0 := a 1 ^ p * b 0 ^ q + a 1 ^ q * b 0 ^ p
  set u1 := a 0 ^ (p + q) + b 0 ^ (p + q)
  set v1 := a 1 ^ (p + q) + b 1 ^ (p + q)
  set u0 := a 0 ^ (p + q) + b 1 ^ (p + q)
  set v0 := a 1 ^ (p + q) + b 0 ^ (p + q)
  have hx1_nn : 0 ≤ x1 := add_nonneg (mul_nonneg (Real.rpow_nonneg (ha 0) _) (Real.rpow_nonneg (hb 0) _))
    (mul_nonneg (Real.rpow_nonneg (ha 0) _) (Real.rpow_nonneg (hb 0) _))
  have hy1_nn : 0 ≤ y1 := add_nonneg (mul_nonneg (Real.rpow_nonneg (ha 1) _) (Real.rpow_nonneg (hb 1) _))
    (mul_nonneg (Real.rpow_nonneg (ha 1) _) (Real.rpow_nonneg (hb 1) _))
  have hx0_nn : 0 ≤ x0 := add_nonneg (mul_nonneg (Real.rpow_nonneg (ha 0) _) (Real.rpow_nonneg (hb 1) _))
    (mul_nonneg (Real.rpow_nonneg (ha 0) _) (Real.rpow_nonneg (hb 1) _))
  have hy0_nn : 0 ≤ y0 := add_nonneg (mul_nonneg (Real.rpow_nonneg (ha 1) _) (Real.rpow_nonneg (hb 0) _))
    (mul_nonneg (Real.rpow_nonneg (ha 1) _) (Real.rpow_nonneg (hb 0) _))
  have hx1_le : x1 ≤ u1 := scalar_young_crossed (ha 0) (hb 0) hp hq
  have hy1_le : y1 ≤ v1 := scalar_young_crossed (ha 1) (hb 1) hp hq
  have hx0_le : x0 ≤ u0 := scalar_young_crossed (ha 0) (hb 1) hp hq
  have hy0_le : y0 ≤ v0 := scalar_young_crossed (ha 1) (hb 0) hp hq
  -- Exact linear-in-`t` identities for `rPlus H ^ 2`, `rMinus H ^ 2`, `rPlus N ^ 2`, `rMinus N ^ 2`
  have hrpH_sq : rPlus H ^ 2 = t * (x1 + y1) ^ 2 + (1 - t) * (x0 + y0) ^ 2 := by
    obtain ⟨hq00, hq11, hq01, hq10⟩ := hBp_entries q
    obtain ⟨hp00, hp11, hp01, hp10⟩ := hBp_entries p
    rw [rPlus, Real.sq_sqrt (by positivity)]
    simp only [H, Ap, Matrix.add_apply, Matrix.diagonal_mul,
      hq00, hq11, hq01, hq10, hp00, hp11, hp01, hp10]
    dsimp only [x1, y1, x0, y0]
    linear_combination ((a 0 ^ p - a 1 ^ p) * (b 0 ^ q - b 1 ^ q) +
      (a 0 ^ q - a 1 ^ q) * (b 0 ^ p - b 1 ^ p)) ^ 2 * hw_sq
  have hrmH_sq : rMinus H ^ 2 = t * (x1 - y1) ^ 2 + (1 - t) * (x0 - y0) ^ 2 := by
    obtain ⟨hq00, hq11, hq01, hq10⟩ := hBp_entries q
    obtain ⟨hp00, hp11, hp01, hp10⟩ := hBp_entries p
    rw [rMinus, Real.sq_sqrt (by positivity)]
    simp only [H, Ap, Matrix.add_apply, Matrix.diagonal_mul,
      hq00, hq11, hq01, hq10, hp00, hp11, hp01, hp10]
    dsimp only [x1, y1, x0, y0]
    linear_combination ((a 0 ^ p + a 1 ^ p) * (b 0 ^ q - b 1 ^ q) +
      (a 0 ^ q + a 1 ^ q) * (b 0 ^ p - b 1 ^ p)) ^ 2 * hw_sq
  have hrpN_sq : rPlus N ^ 2 = t * (u1 + v1) ^ 2 + (1 - t) * (u0 + v0) ^ 2 := by
    obtain ⟨hpq00, hpq11, hpq01, hpq10⟩ := hBp_entries (p + q)
    rw [rPlus, Real.sq_sqrt (by positivity)]
    simp only [N, Ap, Matrix.add_apply, Matrix.diagonal_apply, ite_true, ite_false,
      Fin.isValue, zero_ne_one, one_ne_zero, zero_add, hpq00, hpq11, hpq01, hpq10]
    dsimp only [u1, v1, u0, v0]
    ring
  have hrmN_sq : rMinus N ^ 2 = t * (u1 - v1) ^ 2 + (1 - t) * (u0 - v0) ^ 2 := by
    obtain ⟨hpq00, hpq11, hpq01, hpq10⟩ := hBp_entries (p + q)
    rw [rMinus, Real.sq_sqrt (by positivity)]
    simp only [N, Ap, Matrix.add_apply, Matrix.diagonal_apply, ite_true, ite_false,
      Fin.isValue, zero_ne_one, one_ne_zero, zero_add, hpq00, hpq11, hpq01, hpq10]
    dsimp only [u1, v1, u0, v0]
    linear_combination (2 * (b 0 ^ (p + q) - b 1 ^ (p + q))) ^ 2 * hw_sq
  -- Trace norm (Ky Fan 2-norm)
  have htrace : max (rPlus M) (rMinus M) ≤ max (rPlus N) (rMinus N) := by
    have hrpH_le_N : rPlus H ≤ rPlus N := by
      have hsq : rPlus H ^ 2 ≤ rPlus N ^ 2 := by
        rw [hrpH_sq, hrpN_sq]
        have h1 : (x1 + y1) ^ 2 ≤ (u1 + v1) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg hx1_nn hy1_nn) (add_le_add hx1_le hy1_le) 2
        have h0 : (x0 + y0) ^ 2 ≤ (u0 + v0) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg hx0_nn hy0_nn) (add_le_add hx0_le hy0_le) 2
        exact add_le_add (mul_le_mul_of_nonneg_left h1 ht0)
          (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1))
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (show 0 ≤ rPlus H from Real.sqrt_nonneg _),
        Real.sqrt_sq (show 0 ≤ rPlus N from Real.sqrt_nonneg _)] at h1
      exact h1
    have hrmH_le_N : rMinus H ≤ rPlus N := by
      have hsq : rMinus H ^ 2 ≤ rPlus N ^ 2 := by
        rw [hrmH_sq, hrpN_sq]
        have h1 : (x1 - y1) ^ 2 ≤ (u1 + v1) ^ 2 := by
          have ha : |x1 - y1| ≤ u1 + v1 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [← sq_abs (x1 - y1)]
          exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        have h0 : (x0 - y0) ^ 2 ≤ (u0 + v0) ^ 2 := by
          have ha : |x0 - y0| ≤ u0 + v0 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [← sq_abs (x0 - y0)]
          exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        exact add_le_add (mul_le_mul_of_nonneg_left h1 ht0)
          (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1))
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (show 0 ≤ rMinus H from Real.sqrt_nonneg _),
        Real.sqrt_sq (show 0 ≤ rPlus N from Real.sqrt_nonneg _)] at h1
      exact h1
    have h1 : rPlus M ≤ rPlus N := hrPlus_le.trans hrpH_le_N
    have h2 : rMinus M ≤ rPlus N := by rw [hrMinus_eq]; exact hrmH_le_N
    exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_left _ _))
  -- Frobenius norm
  have hfrob : frobNormSq M ≤ frobNormSq N := by
    rw [frobNormSq_fin_two, frobNormSq_fin_two]
    have h1 : rPlus M ^ 2 ≤ rPlus H ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hrPlus_le 2
    have h2 : rPlus H ^ 2 + rMinus H ^ 2 ≤ rPlus N ^ 2 + rMinus N ^ 2 := by
      rw [hrpH_sq, hrmH_sq, hrpN_sq, hrmN_sq]
      have hxy1 : (x1 + y1) ^ 2 + (x1 - y1) ^ 2 ≤ (u1 + v1) ^ 2 + (u1 - v1) ^ 2 := by
        have hx := pow_le_pow_left₀ hx1_nn hx1_le 2
        have hy := pow_le_pow_left₀ hy1_nn hy1_le 2
        linarith [show (x1 + y1) ^ 2 + (x1 - y1) ^ 2 = 2 * (x1 ^ 2 + y1 ^ 2) by ring,
          show (u1 + v1) ^ 2 + (u1 - v1) ^ 2 = 2 * (u1 ^ 2 + v1 ^ 2) by ring]
      have hxy0 : (x0 + y0) ^ 2 + (x0 - y0) ^ 2 ≤ (u0 + v0) ^ 2 + (u0 - v0) ^ 2 := by
        have hx := pow_le_pow_left₀ hx0_nn hx0_le 2
        have hy := pow_le_pow_left₀ hy0_nn hy0_le 2
        linarith [show (x0 + y0) ^ 2 + (x0 - y0) ^ 2 = 2 * (x0 ^ 2 + y0 ^ 2) by ring,
          show (u0 + v0) ^ 2 + (u0 - v0) ^ 2 = 2 * (u0 ^ 2 + v0 ^ 2) by ring]
      have hsum := add_le_add (mul_le_mul_of_nonneg_left hxy1 ht0)
        (mul_le_mul_of_nonneg_left hxy0 (sub_nonneg.mpr ht1))
      linarith
    rw [hrMinus_eq]
    linarith
  -- Operator norm (Ky Fan 1-norm) via `opNorm2 M ≤ opNorm2 H ≤ opNorm2 N`
  have hop : (rPlus M + rMinus M) / 2 ≤ (rPlus N + rMinus N) / 2 := by
    have hMH : opNorm2 M ≤ opNorm2 H := by
      unfold opNorm2
      linarith [hrPlus_le, hrMinus_eq]
    have hHN : opNorm2 H ≤ opNorm2 N := by
      -- Approximate `(a, b)` by `(a + ε, b + ε)` for `ε > 0` and apply `heinz_opNorm2_pos`
      let aε : ℝ → Fin 2 → ℝ := fun ε i => (a i + ε) ^ (p + q)
      let bε : ℝ → Fin 2 → ℝ := fun ε j => (b j + ε) ^ (p + q)
      set θ := p / (p + q)
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h1θ : 1 - θ = q / (p + q) := by
        dsimp only [θ]
        field_simp [ne_of_gt (by linarith : 0 < p + q)]
        ring
      let Hε : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε =>
        diagonal (fun i => (a i + ε) ^ p) * (Q * diagonal (fun j => (b j + ε) ^ q) * Qᵀ) +
        diagonal (fun i => (a i + ε) ^ q) * (Q * diagonal (fun j => (b j + ε) ^ p) * Qᵀ)
      let Nε : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε =>
        diagonal (fun i => (a i + ε) ^ (p + q)) + Q * diagonal (fun j => (b j + ε) ^ (p + q)) * Qᵀ
      have hε_le : ∀ ε > 0, opNorm2 (Hε ε) ≤ opNorm2 (Nε ε) := by
        intro ε hε
        have haε : ∀ i, 0 < aε ε i := fun i => Real.rpow_pos_of_pos (by linarith [ha i]) _
        have hbε : ∀ j, 0 < bε ε j := fun j => Real.rpow_pos_of_pos (by linarith [hb j]) _
        have hpos := heinz_opNorm2_pos (aε ε) (bε ε) haε hbε Q hQ1 hQ2 hθ0 hθ1
        have hpow_p : ∀ x : ℝ, 0 ≤ x → (x ^ (p + q)) ^ θ = x ^ p := by
          intro x hx
          rw [← Real.rpow_mul hx]
          congr 1; dsimp only [θ]; field_simp [ne_of_gt (by linarith : 0 < p + q)]
        have hpow_q : ∀ x : ℝ, 0 ≤ x → (x ^ (p + q)) ^ (1 - θ) = x ^ q := by
          intro x hx
          rw [← Real.rpow_mul hx, h1θ]
          congr 1; field_simp [ne_of_gt (by linarith : 0 < p + q)]
        have hH_eq : diagonal (fun i => aε ε i ^ θ) *
            (Q * diagonal (fun j => bε ε j ^ (1 - θ)) * Qᵀ) +
            diagonal (fun i => aε ε i ^ (1 - θ)) *
            (Q * diagonal (fun j => bε ε j ^ θ) * Qᵀ) = Hε ε := by
          dsimp only [aε, bε, Hε]
          have hd1 : diagonal (fun i => ((a i + ε) ^ (p + q)) ^ θ) = diagonal (fun i => (a i + ε) ^ p) := by
            congr 1; ext i; exact hpow_p (a i + ε) (by linarith [ha i])
          have hd2 : diagonal (fun j => ((b j + ε) ^ (p + q)) ^ (1 - θ)) = diagonal (fun j => (b j + ε) ^ q) := by
            congr 1; ext j; exact hpow_q (b j + ε) (by linarith [hb j])
          have hd3 : diagonal (fun i => ((a i + ε) ^ (p + q)) ^ (1 - θ)) = diagonal (fun i => (a i + ε) ^ q) := by
            congr 1; ext i; exact hpow_q (a i + ε) (by linarith [ha i])
          have hd4 : diagonal (fun j => ((b j + ε) ^ (p + q)) ^ θ) = diagonal (fun j => (b j + ε) ^ p) := by
            congr 1; ext j; exact hpow_p (b j + ε) (by linarith [hb j])
          rw [hd1, hd2, hd3, hd4]
        have hN_eq : diagonal (fun i => aε ε i ^ (1 : ℝ)) +
            Q * diagonal (fun j => bε ε j ^ (1 : ℝ)) * Qᵀ = Nε ε := by
          dsimp only [aε, bε, Nε]
          simp only [Real.rpow_one]
        dsimp only at hpos
        rwa [hH_eq, hN_eq] at hpos
      have hH_cont : ContinuousAt (fun ε => opNorm2 (Hε ε)) 0 := by
        have hE : ∀ i j, ContinuousAt (fun ε => Hε ε i j) 0 := by
          intro i j
          dsimp only [Hε]
          fin_cases i <;> fin_cases j <;>
          · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
              Matrix.transpose_apply, Fin.sum_univ_two]
            fun_prop (disch := first | exact le_of_lt hp | exact le_of_lt hq)
        unfold opNorm2 rPlus rMinus
        exact ((ContinuousAt.sqrt
          ((((hE 0 0).add (hE 1 1)).pow 2).add (((hE 0 1).sub (hE 1 0)).pow 2))).add
          (ContinuousAt.sqrt
          ((((hE 0 0).sub (hE 1 1)).pow 2).add (((hE 0 1).add (hE 1 0)).pow 2)))).div_const 2
      have hN_cont : ContinuousAt (fun ε => opNorm2 (Nε ε)) 0 := by
        have hE : ∀ i j, ContinuousAt (fun ε => Nε ε i j) 0 := by
          intro i j
          dsimp only [Nε]
          fin_cases i <;> fin_cases j <;>
          · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
              Matrix.transpose_apply, Fin.sum_univ_two]
            fun_prop (disch := linarith)
        unfold opNorm2 rPlus rMinus
        exact ((ContinuousAt.sqrt
          ((((hE 0 0).add (hE 1 1)).pow 2).add (((hE 0 1).sub (hE 1 0)).pow 2))).add
          (ContinuousAt.sqrt
          ((((hE 0 0).sub (hE 1 1)).pow 2).add (((hE 0 1).add (hE 1 0)).pow 2)))).div_const 2
      have hH0 : Hε 0 = H := by simp [Hε, H, Ap, Bp]
      have hN0 : Nε 0 = N := by simp [Nε, N, Ap, Bp]
      have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hle := le_of_tendsto_of_tendsto (hH_cont.tendsto.comp hseq) (hN_cont.tendsto.comp hseq)
        (Filter.Eventually.of_forall fun n => hε_le _ (by positivity))
      simpa [hH0, hN0] using hle
    exact hMH.trans hHN
  exact ⟨hop, htrace, hfrob⟩

lemma conjunct2 :
    ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef)
      (p q : ℝ), 0 < p → 0 < q →
      let M := psdPow A hA p * psdPow B hB q + psdPow B hB p * psdPow A hA q
      let N := psdPow A hA (p + q) + psdPow B hB (p + q)
      (rPlus M + rMinus M) / 2 ≤ (rPlus N + rMinus N) / 2 ∧
      max (rPlus M) (rMinus M) ≤ max (rPlus N) (rMinus N) ∧
      frobNormSq M ≤ frobNormSq N := by
  intro A B hA hB p q hp hq
  set U := hA.isHermitian.eigenvectorUnitary.1
  set V := hB.isHermitian.eigenvectorUnitary.1
  have hU1 : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU2 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hV1 : V * Vᵀ = 1 := by
    have := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hV2 : Vᵀ * V = 1 := by
    have := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  set Q := Uᵀ * V
  have hQ1 : Q * Qᵀ = 1 := by
    dsimp only [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, hV1, Matrix.one_mul, hU2]
  have hQ2 : Qᵀ * Q = 1 := by
    dsimp only [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU1, Matrix.one_mul, hV2]
  set a := hA.isHermitian.eigenvalues
  set b := hB.isHermitian.eigenvalues
  have hAp : ∀ r, Uᵀ * psdPow A hA r * U = diagonal (fun i => a i ^ r) := by
    intro r
    unfold psdPow
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc
      Uᵀ * (U * diagonal (fun i => a i ^ r) * Uᵀ) * U
        = (Uᵀ * U) * diagonal (fun i => a i ^ r) * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => a i ^ r) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  have hBp : ∀ r, Uᵀ * psdPow B hB r * U = Q * diagonal (fun j => b j ^ r) * Qᵀ := by
    intro r
    unfold psdPow
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Q, V, b,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  set M := psdPow A hA p * psdPow B hB q + psdPow B hB p * psdPow A hA q
  set N := psdPow A hA (p + q) + psdPow B hB (p + q)
  have hM_conj : Uᵀ * M * U =
      diagonal (fun i => a i ^ p) * (Q * diagonal (fun j => b j ^ q) * Qᵀ) +
      (Q * diagonal (fun j => b j ^ p) * Qᵀ) * diagonal (fun i => a i ^ q) := by
    dsimp only [M]
    rw [Matrix.mul_add, Matrix.add_mul, ← hAp p, ← hAp q, ← hBp p, ← hBp q]
    have h1 : (Uᵀ * psdPow A hA p * U) * (Uᵀ * psdPow B hB q * U) =
        Uᵀ * (psdPow A hA p * psdPow B hB q) * U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hU1, Matrix.one_mul]
    have h2 : (Uᵀ * psdPow B hB p * U) * (Uᵀ * psdPow A hA q * U) =
        Uᵀ * (psdPow B hB p * psdPow A hA q) * U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hU1, Matrix.one_mul]
    rw [h1, h2]
  have hN_conj : Uᵀ * N * U =
      diagonal (fun i => a i ^ (p + q)) + Q * diagonal (fun j => b j ^ (p + q)) * Qᵀ := by
    dsimp only [N]
    rw [Matrix.mul_add, Matrix.add_mul, hAp (p + q), hBp (p + q)]
  have hdiag := crossed_heinz_fin_two_diag a b hA.eigenvalues_nonneg hB.eigenvalues_nonneg
    Q hQ1 hQ2 hp hq
  dsimp only at hdiag ⊢
  rw [← hM_conj, ← hN_conj,
    rPlus_conj_orth U M hU1 hU2, rMinus_conj_orth U M hU1 hU2,
    rPlus_conj_orth U N hU1 hU2, rMinus_conj_orth U N hU1 hU2,
    frobNormSq_conj_orth U M hU1 hU2, frobNormSq_conj_orth U N hU1 hU2] at hdiag
  exact hdiag

/-- Two-dimensional Ky Fan dominance for symmetric convex monotone gauge functions. -/
lemma ky_fan_dominance_two {s₁ s₂ t₁ t₂ : ℝ}
    (hs2 : 0 ≤ s₂) (hs : s₂ ≤ s₁)
    (h1 : s₁ ≤ t₁) (h12 : s₁ + s₂ ≤ t₁ + t₂)
    (Φ : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, Φ x y = Φ y x)
    (hmono : ∀ x₁ x₂ y₁ y₂, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → Φ x₁ y₁ ≤ Φ x₂ y₂)
    (hconv : ∀ x₁ x₂ y₁ y₂ t, 0 ≤ t → t ≤ 1 →
      Φ (t * x₁ + (1 - t) * x₂) (t * y₁ + (1 - t) * y₂) ≤
        t * Φ x₁ y₁ + (1 - t) * Φ x₂ y₂) :
    Φ s₁ s₂ ≤ Φ t₁ t₂ := by
  by_cases h2 : s₂ ≤ t₂
  · exact hmono s₁ t₁ s₂ t₂ (le_trans hs2 hs) h1 hs2 h2
  · push Not at h2
    have htdiff : 0 < t₁ - t₂ := by linarith
    set s₁' := t₁ + t₂ - s₂
    have hs1_le : s₁ ≤ s₁' := by linarith
    have hs1'_le : s₁' ≤ t₁ := by linarith
    set α := (s₁' - t₂) / (t₁ - t₂)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt htdiff)
    have hα1 : α ≤ 1 := (div_le_one htdiff).mpr (by linarith)
    have hx : α * t₁ + (1 - α) * t₂ = s₁' := by
      dsimp only [α]
      field_simp [ne_of_gt htdiff]
      ring
    have hy : α * t₂ + (1 - α) * t₁ = s₂ := by
      dsimp only [α, s₁']
      field_simp [ne_of_gt htdiff]
      ring
    calc
      Φ s₁ s₂ ≤ Φ s₁' s₂ := hmono s₁ s₁' s₂ s₂ (le_trans hs2 hs) hs1_le hs2 le_rfl
      _ = Φ (α * t₁ + (1 - α) * t₂) (α * t₂ + (1 - α) * t₁) := by rw [hx, hy]
      _ ≤ α * Φ t₁ t₂ + (1 - α) * Φ t₂ t₁ := hconv t₁ t₂ t₂ t₁ α hα0 hα1
      _ = Φ t₁ t₂ := by rw [hsym t₂ t₁]; ring

lemma conjunct3 :
    ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef)
      (p q : ℝ), 0 < p → 0 < q →
      ∀ (Φ : ℝ → ℝ → ℝ),
        (∀ x y, Φ x y = Φ y x) →
        (∀ x₁ x₂ y₁ y₂, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → Φ x₁ y₁ ≤ Φ x₂ y₂) →
        (∀ x₁ x₂ y₁ y₂ t, 0 ≤ t → t ≤ 1 →
          Φ (t * x₁ + (1 - t) * x₂) (t * y₁ + (1 - t) * y₂) ≤
            t * Φ x₁ y₁ + (1 - t) * Φ x₂ y₂) →
        let M := psdPow A hA p * psdPow B hB q + psdPow B hB p * psdPow A hA q
        let N := psdPow A hA (p + q) + psdPow B hB (p + q)
        Φ ((rPlus M + rMinus M) / 2) |(rPlus M - rMinus M) / 2| ≤
          Φ ((rPlus N + rMinus N) / 2) |(rPlus N - rMinus N) / 2| := by
  intro A B hA hB p q hp hq Φ hsym hmono hconv
  set M := psdPow A hA p * psdPow B hB q + psdPow B hB p * psdPow A hA q
  set N := psdPow A hA (p + q) + psdPow B hB (p + q)
  obtain ⟨h1, h12, _⟩ := conjunct2 A B hA hB p q hp hq
  have hM := conjunct1 M
  have hN := conjunct1 N
  have hsumM : (rPlus M + rMinus M) / 2 + |(rPlus M - rMinus M) / 2| = max (rPlus M) (rMinus M) :=
    (hM.2 _ _ hM.1).2.2
  have hsumN : (rPlus N + rMinus N) / 2 + |(rPlus N - rMinus N) / 2| = max (rPlus N) (rMinus N) :=
    (hN.2 _ _ hN.1).2.2
  exact ky_fan_dominance_two hM.1.2.1 hM.1.1 h1 (by linarith) Φ hsym hmono hconv

/-! ## Part 5: Arbitrary-dimension Crossed-Heinz inequalities for `p = q > 0` (Conjunct 4) -/

lemma trace_sq_le_frobNormSq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (X * X).trace ≤ frobNormSq X := by
  rw [Matrix.trace]
  unfold frobNormSq
  have hsum : ∑ i : Fin n, (X * X).diag i = ∑ i : Fin n, ∑ j : Fin n, X i j * X j i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_apply]
  rw [hsum]
  have h1 : 2 * ∑ i : Fin n, ∑ j : Fin n, X i j * X j i ≤
      (∑ i : Fin n, ∑ j : Fin n, X i j ^ 2) + (∑ i : Fin n, ∑ j : Fin n, X j i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg (X i j - X j i)]
  have hcomm : ∑ i : Fin n, ∑ j : Fin n, X j i ^ 2 = ∑ i : Fin n, ∑ j : Fin n, X i j ^ 2 :=
    Finset.sum_comm
  linarith

lemma conjunct4 :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef)
      (p : ℝ), 0 < p →
      let M := psdPow A hA p * psdPow B hB p + psdPow B hB p * psdPow A hA p
      let N := psdPow A hA (2 * p) + psdPow B hB (2 * p)
      frobNormSq M ≤ frobNormSq N ∧
      ∀ x y : Fin n → ℝ,
        |dotProduct x (M.mulVec y)| ^ 2 ≤
          dotProduct x (N.mulVec x) * dotProduct y (N.mulVec y) := by
  intro n A B hA hB p hp
  set P := psdPow A hA p
  set Q := psdPow B hB p
  have hPt : Pᵀ = P := psdPow_transpose A hA p
  have hQt : Qᵀ = Q := psdPow_transpose B hB p
  have hP2 : P * P = psdPow A hA (2 * p) := by
    rw [psdPow_mul_psdPow A hA hp hp]; congr 1; ring
  have hQ2 : Q * Q = psdPow B hB (2 * p) := by
    rw [psdPow_mul_psdPow B hB hp hp]; congr 1; ring
  constructor
  · -- Frobenius norm
    rw [← hP2, ← hQ2, frobNormSq_eq_trace, frobNormSq_eq_trace]
    have hM_exp : ((P * Q + Q * P)ᵀ * (P * Q + Q * P)).trace =
        2 * (P * P * (Q * Q)).trace + 2 * ((P * Q) * (P * Q)).trace := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hPt, hQt,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add]
      have t1 : (Q * P * (P * Q)).trace = (P * P * (Q * Q)).trace := by
        calc
          (Q * P * (P * Q)).trace = (Q * (P * P * Q)).trace := by simp only [Matrix.mul_assoc]
          _ = (P * P * Q * Q).trace := by rw [Matrix.trace_mul_comm]
          _ = (P * P * (Q * Q)).trace := by simp only [Matrix.mul_assoc]
      have t2 : (P * Q * (Q * P)).trace = (P * P * (Q * Q)).trace := by
        calc
          (P * Q * (Q * P)).trace = (P * (Q * Q * P)).trace := by simp only [Matrix.mul_assoc]
          _ = (Q * Q * P * P).trace := by rw [Matrix.trace_mul_comm]
          _ = (Q * Q * (P * P)).trace := by simp only [Matrix.mul_assoc]
          _ = (P * P * (Q * Q)).trace := Matrix.trace_mul_comm _ _
      have t3 : (Q * P * (Q * P)).trace = ((P * Q) * (P * Q)).trace := by
        calc
          (Q * P * (Q * P)).trace = (Q * (P * Q * P)).trace := by simp only [Matrix.mul_assoc]
          _ = (P * Q * P * Q).trace := by rw [Matrix.trace_mul_comm]
          _ = ((P * Q) * (P * Q)).trace := by simp only [Matrix.mul_assoc]
      rw [t1, t2, t3]
      ring
    have hN_exp : ((P * P + Q * Q)ᵀ * (P * P + Q * Q)).trace =
        (P * P * (P * P)).trace + (Q * Q * (Q * Q)).trace + 2 * (P * P * (Q * Q)).trace := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hPt, hQt,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_mul_comm (Q * Q) (P * P)]
      ring
    have h1 : ((P * Q) * (P * Q)).trace ≤ (P * P * (Q * Q)).trace := by
      have hle := trace_sq_le_frobNormSq (P * Q)
      rw [frobNormSq_eq_trace, Matrix.transpose_mul, hPt, hQt] at hle
      have heq : (Q * P * (P * Q)).trace = (P * P * (Q * Q)).trace := by
        calc
          (Q * P * (P * Q)).trace = (Q * (P * P * Q)).trace := by simp only [Matrix.mul_assoc]
          _ = (P * P * Q * Q).trace := by rw [Matrix.trace_mul_comm]
          _ = (P * P * (Q * Q)).trace := by simp only [Matrix.mul_assoc]
      rwa [heq] at hle
    have h2 : 2 * (P * P * (Q * Q)).trace ≤ (P * P * (P * P)).trace + (Q * Q * (Q * Q)).trace := by
      have hnn := frobNormSq_nonneg (P * P - Q * Q)
      rw [frobNormSq_eq_trace, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        hPt, hQt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm (Q * Q) (P * P)] at hnn
      linarith
    rw [hM_exp, hN_exp]
    linarith
  · -- Operator-norm bilinear bound
    intro x y
    rw [← hP2, ← hQ2, sq_abs]
    have hsym_dot : ∀ (R : Matrix (Fin n) (Fin n) ℝ), Rᵀ = R → ∀ (u v : Fin n → ℝ),
        dotProduct u (R.mulVec v) = dotProduct (R.mulVec u) v := by
      intro R hR u v
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : R i j = R j i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hR j) i
      rw [hij]
      ring
    have hM_dot : dotProduct x ((P * Q + Q * P).mulVec y) =
        dotProduct (P.mulVec x) (Q.mulVec y) + dotProduct (Q.mulVec x) (P.mulVec y) := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hsym_dot P hPt x (Q.mulVec y), hsym_dot Q hQt x (P.mulVec y)]
    have hNx : dotProduct x ((P * P + Q * Q).mulVec x) =
        dotProduct (P.mulVec x) (P.mulVec x) + dotProduct (Q.mulVec x) (Q.mulVec x) := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hsym_dot P hPt x (P.mulVec x), hsym_dot Q hQt x (Q.mulVec x)]
    have hNy : dotProduct y ((P * P + Q * Q).mulVec y) =
        dotProduct (P.mulVec y) (P.mulVec y) + dotProduct (Q.mulVec y) (Q.mulVec y) := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hsym_dot P hPt y (P.mulVec y), hsym_dot Q hQt y (Q.mulVec y)]
    have hcs : ∀ u v : Fin n → ℝ, dotProduct u v ^ 2 ≤ dotProduct u u * dotProduct v v := by
      intro u v
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hnn : ∀ u : Fin n → ℝ, 0 ≤ dotProduct u u := fun u =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    set px := P.mulVec x
    set qx := Q.mulVec x
    set py := P.mulVec y
    set qy := Q.mulVec y
    have h1 := hcs px qy
    have h2 := hcs qx py
    have hpx := hnn px
    have hqx := hnn qx
    have hpy := hnn py
    have hqy := hnn qy
    have habs1 : |dotProduct px qy| ≤ Real.sqrt (dotProduct px px) * Real.sqrt (dotProduct qy qy) := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul hpx] using Real.sqrt_le_sqrt h1
    have habs2 : |dotProduct qx py| ≤ Real.sqrt (dotProduct qx qx) * Real.sqrt (dotProduct py py) := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul hqx] using Real.sqrt_le_sqrt h2
    have htri : |dotProduct px qy + dotProduct qx py| ≤
        Real.sqrt (dotProduct px px) * Real.sqrt (dotProduct qy qy) +
        Real.sqrt (dotProduct qx qx) * Real.sqrt (dotProduct py py) :=
      (abs_add_le _ _).trans (add_le_add habs1 habs2)
    have hsq_tri : (dotProduct px qy + dotProduct qx py) ^ 2 ≤
        (Real.sqrt (dotProduct px px) * Real.sqrt (dotProduct qy qy) +
         Real.sqrt (dotProduct qx qx) * Real.sqrt (dotProduct py py)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hsq_cs : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
        (Real.sqrt a * Real.sqrt d + Real.sqrt b * Real.sqrt c) ^ 2 ≤ (a + b) * (c + d) := by
      intro a b c d ha hb hc hd
      have hdiff := sq_nonneg (Real.sqrt a * Real.sqrt c - Real.sqrt b * Real.sqrt d)
      have s1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
      have s2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
      have s3 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
      have s4 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
      nlinarith
    rw [hM_dot, hNx, hNy]
    exact hsq_tri.trans (hsq_cs _ _ _ _ hpx hqx hpy hqy)

end OMA.P_arxiv_2610_04567_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04567_c2.main :=
  ⟨OMA.P_arxiv_2610_04567_c2.conjunct1,
   OMA.P_arxiv_2610_04567_c2.conjunct2,
   OMA.P_arxiv_2610_04567_c2.conjunct3,
   OMA.P_arxiv_2610_04567_c2.conjunct4⟩
