import OMAStatements.S_mo_210703
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.P_mo_210703

open OMA.S_mo_210703 Matrix Polynomial

/-! ### Part 1: `PGL_r` conjugation on `M_r(d)` -/

lemma map_C_mul {r : ℕ} {R : Type*} [CommRing R] (A B : Matrix (Fin r) (Fin r) R) :
    (A * B).map Polynomial.C = A.map Polynomial.C * B.map Polynomial.C := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

lemma map_C_one {r : ℕ} {R : Type*} [CommRing R] :
    (1 : Matrix (Fin r) (Fin r) R).map Polynomial.C = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma part1 (R : Type) [CommRing R] (r d : ℕ) (g : GL (Fin r) R)
    (M : Matrix (Fin r) (Fin r) (Polynomial R)) :
    ((∃ c : Rˣ, g.1 = (c : R) • 1) → conjPoly g M = M) ∧
    ((∀ i j, (M i j).natDegree ≤ d) → ∀ i j, (conjPoly g M i j).natDegree ≤ d) ∧
    leadingCoeffMatrix d (conjPoly g M) = g.1 * leadingCoeffMatrix d M * (g⁻¹).1 ∧
    (conjPoly g M).charpoly = M.charpoly := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hinv : (g⁻¹).1 = ((c⁻¹ : Rˣ) : R) • (1 : Matrix (Fin r) (Fin r) R) := by
      have h1 : g.1 * (g⁻¹).1 = 1 := by simpa using g.mul_inv
      have h2 : (c : R) • (g⁻¹).1 = 1 := by simpa [hc] using h1
      have h3 := congrArg (fun X => ((c⁻¹ : Rˣ) : R) • X) h2
      simpa [smul_smul] using h3
    unfold conjPoly
    rw [hc, hinv]
    have hmap : ∀ a : R, (a • (1 : Matrix (Fin r) (Fin r) R)).map Polynomial.C =
        Polynomial.C a • (1 : Matrix (Fin r) (Fin r) (Polynomial R)) := by
      intro a
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hmap, hmap, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]
  · intro hdeg i j
    unfold conjPoly
    simp only [Matrix.mul_apply, Matrix.map_apply]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    have h1 : ((∑ x : Fin r, Polynomial.C (g.1 i x) * M x k) * Polynomial.C ((g⁻¹).1 k j)).natDegree ≤
        (∑ x : Fin r, Polynomial.C (g.1 i x) * M x k).natDegree :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    refine h1.trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simpa using hdeg x k)
  · ext i j
    simp only [leadingCoeffMatrix, conjPoly, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
      Polynomial.finset_sum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
  · unfold conjPoly
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← map_C_mul]
    have hinv : (g⁻¹).1 * g.1 = 1 := by simpa using g.inv_mul
    rw [hinv, map_C_one, Matrix.one_mul]

/-! ### Part 2: Regular nilpotent `regNilp r R` and abelian Toeplitz centralizer -/

lemma regNilp_pow {R : Type} [CommRing R] (r k : ℕ) :
    (regNilp r R) ^ k = Matrix.of fun i j : Fin r => if i.1 + k = j.1 then 1 else 0 := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.one_apply]
    · have hne : i.1 ≠ j.1 := fun h1 => h (Fin.ext h1)
      simp [Matrix.one_apply, h, hne]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, regNilp, Matrix.of_apply]
    by_cases hij : i.1 + (k + 1) = j.1
    · rw [if_pos hij]
      let m : Fin r := ⟨i.1 + k, by omega⟩
      rw [Finset.sum_eq_single m]
      · have hm : i.1 + k + 1 = j.1 := by omega
        simp [m, hm]
      · intro l _ hlm
        have hne : i.1 + k ≠ l.1 := fun h => hlm (Fin.ext h.symm)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ m) hnot
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro l _
      by_cases h1 : i.1 + k = l.1
      · have h2 : l.1 + 1 ≠ j.1 := by omega
        simp [h1, h2]
      · simp [h1]

lemma part2 (R : Type) [CommRing R] (r : ℕ) :
    (regNilp r R) ^ r = 0 ∧
    (∀ A : Matrix (Fin r) (Fin r) R,
      A * regNilp r R = regNilp r R * A ↔
        ∃ c : Fin r → R, ∀ i j : Fin r,
          A i j = if h : i.1 ≤ j.1 then c ⟨j.1 - i.1, by omega⟩ else 0) ∧
    (∀ A B : Matrix (Fin r) (Fin r) R,
      A * regNilp r R = regNilp r R * A →
      B * regNilp r R = regNilp r R * B →
      A * B = B * A) := by
  have hmul_right : ∀ (A : Matrix (Fin r) (Fin r) R) (i j : Fin r),
      (A * regNilp r R) i j = if h : 0 < j.1 then A i ⟨j.1 - 1, by omega⟩ else 0 := by
    intro A i j
    simp only [Matrix.mul_apply, regNilp, Matrix.of_apply]
    by_cases hj : 0 < j.1
    · rw [dif_pos hj]
      let m : Fin r := ⟨j.1 - 1, by omega⟩
      rw [Finset.sum_eq_single m]
      · have hm : m.1 + 1 = j.1 := by dsimp only [m]; omega
        simp [hm, m]
      · intro l _ hlm
        have hne : l.1 + 1 ≠ j.1 := by
          intro h
          apply hlm
          exact Fin.ext (by dsimp only [m]; omega)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ m) hnot
    · rw [dif_neg hj]
      apply Finset.sum_eq_zero
      intro l _
      have hne : l.1 + 1 ≠ j.1 := by omega
      simp [hne]
  have hmul_left : ∀ (A : Matrix (Fin r) (Fin r) R) (i j : Fin r),
      (regNilp r R * A) i j = if h : i.1 + 1 < r then A ⟨i.1 + 1, h⟩ j else 0 := by
    intro A i j
    simp only [Matrix.mul_apply, regNilp, Matrix.of_apply]
    by_cases hi : i.1 + 1 < r
    · rw [dif_pos hi]
      let m : Fin r := ⟨i.1 + 1, hi⟩
      rw [Finset.sum_eq_single m]
      · simp [m]
      · intro l _ hlm
        have hne : i.1 + 1 ≠ l.1 := fun h => hlm (Fin.ext h.symm)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ m) hnot
    · rw [dif_neg hi]
      apply Finset.sum_eq_zero
      intro l _
      have hne : i.1 + 1 ≠ l.1 := by omega
      simp [hne]
  have hiff : ∀ A : Matrix (Fin r) (Fin r) R,
      A * regNilp r R = regNilp r R * A ↔
        ∃ c : Fin r → R, ∀ i j : Fin r,
          A i j = if h : i.1 ≤ j.1 then c ⟨j.1 - i.1, by omega⟩ else 0 := by
    intro A
    constructor
    · intro hcomm
      cases r with
      | zero =>
        exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
      | succ r' =>
        let c : Fin (r' + 1) → R := fun k => A ⟨0, Nat.zero_lt_succ r'⟩ k
        refine ⟨c, ?_⟩
        -- Prove by induction on `i.1`
        have hind : ∀ (m : ℕ) (hm : m < r' + 1) (j : Fin (r' + 1)),
            A ⟨m, hm⟩ j = if h : m ≤ j.1 then c ⟨j.1 - m, by omega⟩ else 0 := by
          intro m
          induction m with
          | zero =>
            intro _ j
            simp [c]
          | succ m ih =>
            intro hm j
            have hstep := congrFun (congrFun hcomm ⟨m, by omega⟩) j
            rw [hmul_right, hmul_left, dif_pos hm] at hstep
            by_cases hj : 0 < j.1
            · rw [dif_pos hj] at hstep
              rw [← hstep, ih (by omega) ⟨j.1 - 1, by omega⟩]
              by_cases hle : m + 1 ≤ j.1
              · rw [dif_pos hle, dif_pos (by dsimp only; omega)]
                congr 1
                exact Fin.ext (by dsimp only; omega)
              · rw [dif_neg hle, dif_neg (by dsimp only; omega)]
            · rw [dif_neg hj] at hstep
              rw [← hstep, dif_neg (by omega)]
        intro i j
        exact hind i.1 i.isLt j
    · rintro ⟨c, hc⟩
      ext i j
      rw [hmul_right, hmul_left]
      by_cases hj : 0 < j.1 <;> by_cases hi : i.1 + 1 < r
      · rw [dif_pos hj, dif_pos hi, hc, hc]
        by_cases hle : i.1 + 1 ≤ j.1
        · rw [dif_pos (by dsimp only; omega), dif_pos hle]
          congr 1
          exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg (by dsimp only; omega), dif_neg hle]
      · rw [dif_pos hj, dif_neg hi, hc, dif_neg (by dsimp only; omega)]
      · rw [dif_neg hj, dif_pos hi, hc, dif_neg (by dsimp only; omega)]
      · rw [dif_neg hj, dif_neg hi]
  refine ⟨?_, hiff, ?_⟩
  · rw [regNilp_pow]
    ext i j
    simp only [Matrix.of_apply, Matrix.zero_apply]
    rw [if_neg (by omega)]
  · intro A B hA hB
    rcases (hiff A).mp hA with ⟨a, ha⟩
    rcases (hiff B).mp hB with ⟨b, hb⟩
    ext i j
    simp only [Matrix.mul_apply]
    by_cases hij : i.1 ≤ j.1
    · -- Both sums equal `∑ t ∈ range (j - i + 1), a t * b (j - i - t)`
      have hterm : ∀ (f g : Fin r → R),
          (∑ k : Fin r,
            (if h1 : i.1 ≤ k.1 then f ⟨k.1 - i.1, by omega⟩ else 0) *
            (if h2 : k.1 ≤ j.1 then g ⟨j.1 - k.1, by omega⟩ else 0)) =
          ∑ k : Fin r,
            (if h1 : i.1 ≤ k.1 then g ⟨k.1 - i.1, by omega⟩ else 0) *
            (if h2 : k.1 ≤ j.1 then f ⟨j.1 - k.1, by omega⟩ else 0) := by
        intro f g
        -- Bijection `k ↦ i + j - k` on `[i, j]`!
        have hsub : ∀ (f' g' : Fin r → R),
            (∑ k : Fin r,
              (if h1 : i.1 ≤ k.1 then f' ⟨k.1 - i.1, by omega⟩ else 0) *
              (if h2 : k.1 ≤ j.1 then g' ⟨j.1 - k.1, by omega⟩ else 0)) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin r => i.1 ≤ k.1 ∧ k.1 ≤ j.1),
              (if h1 : i.1 ≤ k.1 then f' ⟨k.1 - i.1, by omega⟩ else 0) *
              (if h2 : k.1 ≤ j.1 then g' ⟨j.1 - k.1, by omega⟩ else 0) := by
          intro f' g'
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k _ hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hk
          by_cases h1 : i.1 ≤ k.1
          · rw [dif_pos h1, dif_neg (hk h1), mul_zero]
          · rw [dif_neg h1, zero_mul]
        rw [hsub f g, hsub g f]
        refine Finset.sum_bij (fun k hk => ⟨i.1 + j.1 - k.1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (by omega)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨⟨i.1 + j.1 - k.1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · exact Fin.ext (by dsimp only; omega)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [dif_pos hk.1, dif_pos hk.2, dif_pos (by dsimp only; omega), dif_pos (by dsimp only; omega)]
          rw [mul_comm]
          congr 2 <;> exact Fin.ext (by dsimp only; omega)
      have h1 : (∑ k : Fin r, A i k * B k j) =
          ∑ k : Fin r,
            (if h1 : i.1 ≤ k.1 then a ⟨k.1 - i.1, by omega⟩ else 0) *
            (if h2 : k.1 ≤ j.1 then b ⟨j.1 - k.1, by omega⟩ else 0) :=
        Finset.sum_congr rfl fun k _ => by rw [ha i k, hb k j]
      have h2 : (∑ k : Fin r, B i k * A k j) =
          ∑ k : Fin r,
            (if h1 : i.1 ≤ k.1 then b ⟨k.1 - i.1, by omega⟩ else 0) *
            (if h2 : k.1 ≤ j.1 then a ⟨j.1 - k.1, by omega⟩ else 0) :=
        Finset.sum_congr rfl fun k _ => by rw [hb i k, ha k j]
      rw [h1, h2]
      exact hterm a b
    · have hzero : ∀ (f g : Fin r → R),
          (∑ k : Fin r,
            (if h1 : i.1 ≤ k.1 then f ⟨k.1 - i.1, by omega⟩ else 0) *
            (if h2 : k.1 ≤ j.1 then g ⟨j.1 - k.1, by omega⟩ else 0)) = 0 := by
        intro f g
        apply Finset.sum_eq_zero
        intro k _
        by_cases h1 : i.1 ≤ k.1
        · rw [dif_pos h1, dif_neg (by omega), mul_zero]
        · rw [dif_neg h1, zero_mul]
      have h1 : (∑ k : Fin r, A i k * B k j) = 0 := by
        rw [← hzero a b]
        exact Finset.sum_congr rfl fun k _ => by rw [ha i k, hb k j]
      have h2 : (∑ k : Fin r, B i k * A k j) = 0 := by
        rw [← hzero b a]
        exact Finset.sum_congr rfl fun k _ => by rw [hb i k, ha k j]
      rw [h1, h2]

/-! ### Part 3: Canonical Beauville slice and exact spectral curve -/

lemma neg_one_pow_mul_neg {S : Type*} [CommRing S] (k : ℕ) (a b : S) :
    (-1 : S) ^ k * (-a) * (-b) ^ k = -(a * b ^ k) := by
  rw [neg_eq_neg_one_mul b, mul_pow]
  have hsq : (-1 : S) ^ k * (-1 : S) ^ k = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc (-1 : S) ^ k * (-a) * ((-1 : S) ^ k * b ^ k)
      = -(((-1 : S) ^ k * (-1 : S) ^ k) * (a * b ^ k)) := by ring
    _ = -(a * b ^ k) := by rw [hsq, one_mul]

set_option maxHeartbeats 800000 in
lemma beauvilleSlice_charpoly (R : Type) [CommRing R] (r d : ℕ) (c : Fin r → Polynomial R) :
    (beauvilleSlice r d c).charpoly =
      Polynomial.X ^ r -
        ∑ j : Fin r,
          Polynomial.C (c j * (Polynomial.X ^ d) ^ (r - 1 - j.1)) *
            Polynomial.X ^ j.1 := by
  induction r with
  | zero =>
    simp [Matrix.charpoly]
  | succ r ih =>
    cases r with
    | zero =>
      -- `1 × 1` matrix `[[c 0]]`
      have h1 : (beauvilleSlice 1 d c).charpoly = Polynomial.X - Polynomial.C (c 0) := by
        unfold Matrix.charpoly Matrix.charmatrix
        rw [Matrix.det_unique]
        simp [beauvilleSlice]
      rw [h1]
      simp
    | succ r' =>
      -- `(r' + 2) × (r' + 2)` matrix: expand `det (charmatrix ...)` along column 0!
      unfold Matrix.charpoly
      set M := Matrix.charmatrix (beauvilleSlice (r' + 2) d c)
      rw [Matrix.det_succ_column_zero]
      have hcol : ∀ i : Fin (r' + 2),
          i ≠ 0 → i ≠ Fin.last (r' + 1) → M i 0 = 0 := by
        intro i hi0 hil
        have h2 : i.1 ≠ r' + 1 := by
          intro h
          apply hil
          exact Fin.ext (by dsimp only [Fin.last]; omega)
        simp [M, Matrix.charmatrix, beauvilleSlice, hi0, h2]
      have hsum :
          (∑ i : Fin (r' + 2),
            (-1 : Polynomial (Polynomial R)) ^ (i : ℕ) * M i 0 *
              (M.submatrix i.succAbove Fin.succ).det) =
          M 0 0 * (M.submatrix (0 : Fin (r' + 2)).succAbove Fin.succ).det +
          (-1 : Polynomial (Polynomial R)) ^ (r' + 1) * M (Fin.last (r' + 1)) 0 *
            (M.submatrix (Fin.last (r' + 1)).succAbove Fin.succ).det := by
        rw [Fin.sum_univ_succ]
        apply congrArg₂ (· + ·)
        · simp
        · rw [Fin.sum_univ_castSucc]
          have hmid :
              (∑ i : Fin r',
                (-1 : Polynomial (Polynomial R)) ^ (i.castSucc.succ : ℕ) * M i.castSucc.succ 0 *
                  (M.submatrix i.castSucc.succ.succAbove Fin.succ).det) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            have hi0 : i.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
            have hil : i.castSucc.succ ≠ Fin.last (r' + 1) := by
              intro h
              have hv := congrArg Fin.val h
              simp at hv
              omega
            rw [hcol _ hi0 hil, mul_zero, zero_mul]
          rw [hmid, zero_add]
          have hlast : (Fin.last r').succ = Fin.last (r' + 1) := Fin.succ_last r'
          rw [hlast]
          rfl
      rw [hsum]
      have h00 : M 0 0 = Polynomial.X := by
        simp [M, Matrix.charmatrix, beauvilleSlice]
      have hsub0 :
          M.submatrix (0 : Fin (r' + 2)).succAbove Fin.succ =
            Matrix.charmatrix (beauvilleSlice (r' + 1) d (fun j => c j.succ)) := by
        apply Matrix.ext
        intro i j
        simp only [M, Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.charmatrix,
          Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          beauvilleSlice, Fin.succ_inj]
        by_cases h1 : i.1 = r'
        · simp [h1]
        · by_cases h2 : i.1 + 1 = j.1
          · have hj : j.1 ≠ r' + 1 := by have := j.isLt; omega
            simp [h1, h2, hj]
          · simp [h1, h2]
      have hl0 : M (Fin.last (r' + 1)) 0 = -Polynomial.C (c 0) := by
        have hne : (Fin.last (r' + 1) : Fin (r' + 2)) ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        simp [M, Matrix.charmatrix, beauvilleSlice, hne]
      have hdet_lt :
          (M.submatrix (Fin.last (r' + 1)).succAbove Fin.succ).det =
          (-Polynomial.C (Polynomial.X ^ d : Polynomial R)) ^ (r' + 1) := by
        have htri : Matrix.IsLowerTriangular
            (M.submatrix (Fin.last (r' + 1)).succAbove Fin.succ) := by
          intro i j hij
          have hij' : i.1 < j.1 := hij
          simp only [M, Matrix.submatrix_apply, Fin.succAbove_last, Matrix.charmatrix,
            Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            beauvilleSlice]
          have hne_ij : i.castSucc ≠ j.succ := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
            omega
          have h1 : i.1 ≠ r' + 1 := by have := i.isLt; omega
          have h2 : i.1 ≠ j.1 := by omega
          simp [hne_ij, h1, h2]
        rw [Matrix.det_of_isLowerTriangular _ htri]
        have hdiag : ∀ i : Fin (r' + 1),
            (M.submatrix (Fin.last (r' + 1)).succAbove Fin.succ) i i =
              -Polynomial.C (Polynomial.X ^ d : Polynomial R) := by
          intro i
          simp only [M, Matrix.submatrix_apply, Fin.succAbove_last, Matrix.charmatrix,
            Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            beauvilleSlice]
          have hne : i.castSucc ≠ i.succ := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
          have h1 : i.1 ≠ r' + 1 := by have := i.isLt; omega
          simp [hne, h1]
        simp only [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h00, hsub0, hl0, hdet_lt]
      have hih : (Matrix.charmatrix (beauvilleSlice (r' + 1) d (fun j => c j.succ))).det =
          Polynomial.X ^ (r' + 1) -
            ∑ j : Fin (r' + 1),
              Polynomial.C (c j.succ * (Polynomial.X ^ d) ^ (r' + 1 - 1 - j.1)) *
                Polynomial.X ^ j.1 :=
        ih (fun j => c j.succ)
      rw [hih]
      have hsign : (-1 : Polynomial (Polynomial R)) ^ (r' + 1) * (-Polynomial.C (c 0)) *
          (-Polynomial.C (Polynomial.X ^ d : Polynomial R)) ^ (r' + 1) =
          -Polynomial.C (c 0 * (Polynomial.X ^ d) ^ (r' + 1)) := by
        have h1 := neg_one_pow_mul_neg (S := Polynomial (Polynomial R)) (r' + 1)
          (Polynomial.C (c 0)) (Polynomial.C (Polynomial.X ^ d : Polynomial R))
        rw [← Polynomial.C_pow, ← Polynomial.C_mul] at h1
        exact h1
      rw [hsign, mul_sub, Finset.mul_sum]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Fin.val_succ]
      have hsum_eq :
          (∑ j : Fin (r' + 1),
            Polynomial.X * (Polynomial.C (c j.succ * (Polynomial.X ^ d) ^ (r' + 1 - 1 - j.1)) *
              Polynomial.X ^ j.1)) =
          ∑ j : Fin (r' + 1),
            Polynomial.C (c j.succ * (Polynomial.X ^ d) ^ (r' + 2 - 1 - (j.1 + 1))) *
              Polynomial.X ^ (j.1 + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        have hsub : r' + 1 - 1 - j.1 = r' + 2 - 1 - (j.1 + 1) := by omega
        rw [hsub, pow_succ]
        ring
      rw [hsum_eq, show r' + 1 + 1 - 1 = r' + 1 by omega, pow_succ]
      ring

lemma part3 :
    (∀ (R : Type) [CommRing R] (r d : ℕ) (c : Fin r → Polynomial R),
      (∀ j, (c j).natDegree < d) →
        (∀ i j, (beauvilleSlice r d c i j).natDegree ≤ d) ∧
        leadingCoeffMatrix d (beauvilleSlice r d c) = regNilp r R) ∧
    (∀ (R : Type) [CommRing R] (r d : ℕ) (c : Fin r → Polynomial R),
      (beauvilleSlice r d c).charpoly =
        Polynomial.X ^ r -
          ∑ j : Fin r,
            Polynomial.C (c j * (Polynomial.X ^ d) ^ (r - 1 - j.1)) *
              Polynomial.X ^ j.1) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (r d : ℕ) (c₁ c₂ : Fin r → Polynomial R),
      (beauvilleSlice r d c₁).charpoly = (beauvilleSlice r d c₂).charpoly →
      c₁ = c₂) := by
  refine ⟨?_, beauvilleSlice_charpoly, ?_⟩
  · intro R _ r d c hc
    constructor
    · intro i j
      simp only [beauvilleSlice, Matrix.of_apply]
      split_ifs
      · exact le_of_lt (hc j)
      · exact Polynomial.natDegree_X_pow_le d
      · simp
    · ext i j
      simp only [leadingCoeffMatrix, beauvilleSlice, regNilp, Matrix.of_apply]
      by_cases h1 : i.1 + 1 = r
      · rw [if_pos h1, if_neg (by omega)]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hc j)
      · rw [if_neg h1]
        by_cases h2 : i.1 + 1 = j.1
        · rw [if_pos h2, if_pos h2, Polynomial.coeff_X_pow_self]
        · rw [if_neg h2, if_neg h2, Polynomial.coeff_zero]
  · intro R _ _ r d c₁ c₂ heq
    rw [beauvilleSlice_charpoly, beauvilleSlice_charpoly] at heq
    have hsum :
        (∑ j : Fin r, Polynomial.C (c₁ j * (Polynomial.X ^ d) ^ (r - 1 - j.1)) * Polynomial.X ^ j.1) =
        ∑ j : Fin r, Polynomial.C (c₂ j * (Polynomial.X ^ d) ^ (r - 1 - j.1)) * Polynomial.X ^ j.1 := by
      have h1 := congrArg (fun p => Polynomial.X ^ r - p) heq
      simpa using h1
    funext k
    have hcoeff := congrArg (fun p => p.coeff k.1) hsum
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at hcoeff
    · simp only [ite_true] at hcoeff
      have hXd : (Polynomial.X ^ d : Polynomial R) ^ (r - 1 - k.1) ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero)
      exact mul_right_cancel₀ hXd hcoeff
    · intro j _ hjk
      have hne : k.1 ≠ j.1 := fun h => hjk (Fin.ext h.symm)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
    · intro j _ hjk
      have hne : k.1 ≠ j.1 := fun h => hjk (Fin.ext h.symm)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot

/-! ### Part 4: Non-abelian centralizer obstruction for general nilpotent `N = 0` -/

lemma part4 (R : Type) [CommRing R] [Nontrivial R] (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : Matrix (Fin r) (Fin r) R,
      N ^ r = 0 ∧
      ∃ g₁ g₂ : GL (Fin r) R,
        g₁.1 * N = N * g₁.1 ∧ g₂.1 * N = N * g₂.1 ∧ g₁ * g₂ ≠ g₂ * g₁ := by
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let E01 : Matrix (Fin r) (Fin r) R := Matrix.of fun i j => if i = i0 ∧ j = i1 then 1 else 0
  let E10 : Matrix (Fin r) (Fin r) R := Matrix.of fun i j => if i = i1 ∧ j = i0 then 1 else 0
  have hE01_sq : E01 * E01 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, E01, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i1
    · subst hk; simp [h01.symm]
    · simp [hk]
  have hE10_sq : E10 * E10 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, E10, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i0
    · subst hk; simp [h01]
    · simp [hk]
  let g₁ : GL (Fin r) R :=
    { val := 1 + E01
      inv := 1 - E01
      val_inv := by rw [mul_sub, add_mul, add_mul, one_mul, mul_one, one_mul, hE01_sq]; abel
      inv_val := by rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hE01_sq]; abel }
  let g₂ : GL (Fin r) R :=
    { val := 1 + E10
      inv := 1 - E10
      val_inv := by rw [mul_sub, add_mul, add_mul, one_mul, mul_one, one_mul, hE10_sq]; abel
      inv_val := by rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hE10_sq]; abel }
  have hzero_pow : (0 : Matrix (Fin r) (Fin r) R) ^ r = 0 := by
    cases r with
    | zero => omega
    | succ k => rw [pow_succ, Matrix.mul_zero]
  refine ⟨0, hzero_pow, g₁, g₂, by simp, by simp, ?_⟩
  intro hcomm
  have hval : (g₁ * g₂).1 i0 i0 = (g₂ * g₁).1 i0 i0 := by rw [hcomm]
  have hlhs : (g₁ * g₂).1 i0 i0 = (2 : R) := by
    change ((1 + E01) * (1 + E10)) i0 i0 = 2
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, E01, E10, Matrix.of_apply]
    rw [Finset.sum_eq_add i0 i1 h01]
    · simp [h01, h01.symm]; ring
    · rintro k _ ⟨hk0, hk1⟩
      simp [hk0, hk1, Ne.symm hk0]
    · exact fun h => absurd (Finset.mem_univ i0) h
    · exact fun h => absurd (Finset.mem_univ i1) h
  have hrhs : (g₂ * g₁).1 i0 i0 = (1 : R) := by
    change ((1 + E10) * (1 + E01)) i0 i0 = 1
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, E01, E10, Matrix.of_apply]
    rw [Finset.sum_eq_single i0]
    · simp [h01]
    · intro k _ hk0
      simp [hk0, h01, Ne.symm hk0]
    · exact fun h => absurd (Finset.mem_univ i0) h
  rw [hlhs, hrhs] at hval
  have h10 : (1 : R) = 0 := by
    have := congrArg (fun x => x - 1) hval
    rw [sub_self, show (2 : R) - 1 = 1 by ring] at this
    exact this
  exact one_ne_zero h10

end OMA.P_mo_210703

theorem OMA.solution : type_of% @OMA.S_mo_210703.main :=
  ⟨OMA.P_mo_210703.part1,
   OMA.P_mo_210703.part2,
   OMA.P_mo_210703.part3,
   OMA.P_mo_210703.part4⟩
