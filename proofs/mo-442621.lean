import OMAStatements.S_mo_442621
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing

namespace OMA.S_mo_442621

open Matrix

-- =========================================================================
-- Part 1: Real rank 2 (Pᵀ * qMatR * P = stdMat, P.det ≠ 0)
-- =========================================================================

private lemma part1 :
    ∃ P : Matrix (Fin 5) (Fin 5) ℝ, P.det ≠ 0 ∧ Pᵀ * qMatR * P = stdMat := by
  let s : ℝ := Real.sqrt 3
  have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let P : Matrix (Fin 5) (Fin 5) ℝ :=
    ![![1, 0, 0, 0, 0],
      ![0, (1 : ℝ) / 2, 0, (1 : ℝ) / 2, 0],
      ![0, 0, 1, 0, 0],
      ![0, (1 : ℝ) / (2 * s), 0, -(1 : ℝ) / (2 * s), 0],
      ![0, 0, 0, 0, 1]]
  refine ⟨P, ?_, ?_⟩
  · -- Show P.det ≠ 0 by exhibiting an explicit right inverse Q
    let Q : Matrix (Fin 5) (Fin 5) ℝ :=
      ![![1, 0, 0, 0, 0],
        ![0, 1, 0, s, 0],
        ![0, 0, 1, 0, 0],
        ![0, 1, 0, -s, 0],
        ![0, 0, 0, 0, 1]]
    have hPQ : P * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;>
        simp [P, Q] <;> field_simp [hs0] <;> ring
    intro hdet
    have h1 : (P * Q).det = 1 := by rw [hPQ, Matrix.det_one]
    rw [Matrix.det_mul, hdet, zero_mul] at h1
    exact zero_ne_one h1
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;>
      simp [P, qMatR, qMat, stdMat, Matrix.map] <;>
      field_simp [hs0] <;> nlinarith [hs2]

-- =========================================================================
-- Part 2: ℚ-rank is exactly 1 (mod 3 descent for x² + y² = 3 z²)
-- =========================================================================

private lemma int_sq_add_sq_eq_three_sq (x y z : ℤ) (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hnat : ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs = n →
      x ^ 2 + y ^ 2 = 3 * z ^ 2 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y z hsum heq
      by_cases h0 : n = 0
      · subst h0
        have hx : x.natAbs = 0 := by omega
        have hy : y.natAbs = 0 := by omega
        have hz : z.natAbs = 0 := by omega
        exact ⟨Int.natAbs_eq_zero.mp hx, Int.natAbs_eq_zero.mp hy, Int.natAbs_eq_zero.mp hz⟩
      · have hmod : (x ^ 2 + y ^ 2) % 3 = 0 := by rw [heq]; omega
        have hx3 : 3 ∣ x := by
          have : x % 3 = 0 := by
            have hx0 := Int.emod_nonneg x (by norm_num : (3 : ℤ) ≠ 0)
            have hx1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 3)
            have hy0 := Int.emod_nonneg y (by norm_num : (3 : ℤ) ≠ 0)
            have hy1 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 3)
            have hsq : ((x % 3) ^ 2 + (y % 3) ^ 2) % 3 = 0 := by
              have h1 : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
              have h2 : y ^ 2 % 3 = (y % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
              omega
            have hcases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
            have hcasesy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
            rcases hcases with hx | hx | hx <;> rcases hcasesy with hy | hy | hy <;>
              simp [hx, hy] at hsq ⊢
          exact Int.dvd_of_emod_eq_zero this
        have hy3 : 3 ∣ y := by
          have : y % 3 = 0 := by
            have hx0 := Int.emod_nonneg x (by norm_num : (3 : ℤ) ≠ 0)
            have hx1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 3)
            have hy0 := Int.emod_nonneg y (by norm_num : (3 : ℤ) ≠ 0)
            have hy1 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 3)
            have hsq : ((x % 3) ^ 2 + (y % 3) ^ 2) % 3 = 0 := by
              have h1 : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
              have h2 : y ^ 2 % 3 = (y % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
              omega
            have hcases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
            have hcasesy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
            rcases hcases with hx | hx | hx <;> rcases hcasesy with hy | hy | hy <;>
              simp [hx, hy] at hsq ⊢
          exact Int.dvd_of_emod_eq_zero this
        rcases hx3 with ⟨x', rfl⟩
        rcases hy3 with ⟨y', rfl⟩
        have hz3 : 3 ∣ z := by
          have h9 : 3 * (x' ^ 2 + y' ^ 2) = z ^ 2 := by linarith
          have hzm : z ^ 2 % 3 = 0 := by rw [← h9]; omega
          have : z % 3 = 0 := by
            have hz0 := Int.emod_nonneg z (by norm_num : (3 : ℤ) ≠ 0)
            have hz1 := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 3)
            have hsq : (z % 3) ^ 2 % 3 = 0 := by
              have h1 : z ^ 2 % 3 = (z % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
              omega
            have hcases : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
            rcases hcases with hz | hz | hz <;> simp [hz] at hsq ⊢
          exact Int.dvd_of_emod_eq_zero this
        rcases hz3 with ⟨z', rfl⟩
        have heq' : x' ^ 2 + y' ^ 2 = 3 * z' ^ 2 := by linarith
        have hlt : x'.natAbs + y'.natAbs + z'.natAbs < n := by
          have hxabs : (3 * x').natAbs = 3 * x'.natAbs := by simp [Int.natAbs_mul]
          have hyabs : (3 * y').natAbs = 3 * y'.natAbs := by simp [Int.natAbs_mul]
          have hzabs : (3 * z').natAbs = 3 * z'.natAbs := by simp [Int.natAbs_mul]
          omega
        obtain ⟨hx', hy', hz'⟩ := ih _ hlt x' y' z' rfl heq'
        simp [hx', hy', hz']
  exact hnat _ x y z rfl h

private lemma rat_sq_add_sq_eq_three_sq (x y z : ℚ) (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  let D : ℤ := (x.den : ℤ) * (y.den : ℤ) * (z.den : ℤ)
  have hDpos : (0 : ℚ) < (D : ℚ) := by
    have hx : (0 : ℚ) < x.den := Nat.cast_pos.mpr x.pos
    have hy : (0 : ℚ) < y.den := Nat.cast_pos.mpr y.pos
    have hz : (0 : ℚ) < z.den := Nat.cast_pos.mpr z.pos
    dsimp [D]; push_cast; positivity
  have hDne : (D : ℚ) ≠ 0 := ne_of_gt hDpos
  let ix : ℤ := x.num * (y.den : ℤ) * (z.den : ℤ)
  let iy : ℤ := y.num * (x.den : ℤ) * (z.den : ℤ)
  let iz : ℤ := z.num * (x.den : ℤ) * (y.den : ℤ)
  have hix : (ix : ℚ) = (D : ℚ) * x := by
    dsimp [ix, D]; push_cast
    have := Rat.mul_den_eq_num x
    field_simp [show (x.den : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (ne_of_gt x.pos)]
    linarith [this]
  have hiy : (iy : ℚ) = (D : ℚ) * y := by
    dsimp [iy, D]; push_cast
    have := Rat.mul_den_eq_num y
    field_simp [show (y.den : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (ne_of_gt y.pos)]
    linarith [this]
  have hiz : (iz : ℚ) = (D : ℚ) * z := by
    dsimp [iz, D]; push_cast
    have := Rat.mul_den_eq_num z
    field_simp [show (z.den : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (ne_of_gt z.pos)]
    linarith [this]
  have heqQ : ((ix ^ 2 + iy ^ 2 : ℤ) : ℚ) = ((3 * iz ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hix, hiy, hiz]
    calc
      ((D : ℚ) * x) ^ 2 + ((D : ℚ) * y) ^ 2 = (D : ℚ) ^ 2 * (x ^ 2 + y ^ 2) := by ring
      _ = (D : ℚ) ^ 2 * (3 * z ^ 2) := by rw [h]
      _ = 3 * ((D : ℚ) * z) ^ 2 := by ring
  have heqZ : ix ^ 2 + iy ^ 2 = 3 * iz ^ 2 := by exact_mod_cast heqQ
  obtain ⟨hx0, hy0, hz0⟩ := int_sq_add_sq_eq_three_sq ix iy iz heqZ
  have hxQ : (D : ℚ) * x = 0 := by rw [← hix, hx0]; norm_num
  have hyQ : (D : ℚ) * y = 0 := by rw [← hiy, hy0]; norm_num
  have hzQ : (D : ℚ) * z = 0 := by rw [← hiz, hz0]; norm_num
  exact ⟨(mul_eq_zero.mp hxQ).resolve_left hDne,
         (mul_eq_zero.mp hyQ).resolve_left hDne,
         (mul_eq_zero.mp hzQ).resolve_left hDne⟩

private lemma part2_no_2d :
    ¬ ∃ u v : Fin 5 → ℚ, LinearIndependent ℚ ![u, v] ∧
      ∀ a b : ℚ, dotProduct (a • u + b • v) (qMatQ.mulVec (a • u + b • v)) = 0 := by
  rintro ⟨u, v, hli, hiso⟩
  have hQ_eval : ∀ w : Fin 5 → ℚ,
      dotProduct w (qMatQ.mulVec w) = 2 * (w 0 * w 4 + w 1 ^ 2 + w 2 ^ 2 - 3 * w 3 ^ 2) := by
    intro w
    simp [qMatQ, qMat, Matrix.map, dotProduct, mulVec, Fin.sum_univ_five]
    ring
  have hB_eval : ∀ w₁ w₂ : Fin 5 → ℚ,
      dotProduct w₁ (qMatQ.mulVec w₂) =
        w₁ 0 * w₂ 4 + w₁ 4 * w₂ 0 + 2 * w₁ 1 * w₂ 1 + 2 * w₁ 2 * w₂ 2 - 6 * w₁ 3 * w₂ 3 := by
    intro w₁ w₂
    simp [qMatQ, qMat, Matrix.map, dotProduct, mulVec, Fin.sum_univ_five]
    ring
  -- Any isotropic vector w with w 0 = 0 has w 1 = w 2 = w 3 = 0
  have hzero0 : ∀ w : Fin 5 → ℚ, w 0 = 0 → dotProduct w (qMatQ.mulVec w) = 0 →
      w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 := by
    intro w hw0 hwQ
    rw [hQ_eval, hw0] at hwQ
    exact rat_sq_add_sq_eq_three_sq (w 1) (w 2) (w 3) (by linarith)
  -- Construct a nonzero combination w = a • u + b • v with w 0 = 0
  have hcomb_ne : ∀ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) → a • u + b • v ≠ 0 := by
    intro a b hab hzero
    have hlin := Fintype.linearIndependent_iff.mp hli ![a, b] (by
      simpa [Fin.sum_univ_two] using hzero)
    rcases hab with ha | hb
    · exact ha (hlin 0)
    · exact hb (hlin 1)
  have he4 : ∃ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧ (a • u + b • v) 0 = 0 := by
    by_cases hu0 : u 0 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hu0]⟩
    · exact ⟨v 0, -(u 0), Or.inr (neg_ne_zero.mpr hu0), by simp [mul_comm]⟩
  rcases he4 with ⟨a, b, hab, hw0⟩
  let w : Fin 5 → ℚ := a • u + b • v
  have hw_ne : w ≠ 0 := hcomb_ne a b hab
  have ⟨hw1, hw2, hw3⟩ := hzero0 w hw0 (hiso a b)
  have hw4 : w 4 ≠ 0 := by
    intro h4
    apply hw_ne
    ext i
    fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
    · exact hw3
    · exact h4
  -- Every x = c • u + d • v is orthogonal to w, hence x 0 = 0!
  have hall0 : ∀ c d : ℚ, (c • u + d • v) 0 = 0 := by
    intro c d
    let x : Fin 5 → ℚ := c • u + d • v
    have hsum : dotProduct (w + x) (qMatQ.mulVec (w + x)) = 0 := by
      have hwx : w + x = (a + c) • u + (b + d) • v := by
        ext i; simp [w, x]; ring
      rw [hwx]; exact hiso (a + c) (b + d)
    have hwQ : dotProduct w (qMatQ.mulVec w) = 0 := hiso a b
    have hxQ : dotProduct x (qMatQ.mulVec x) = 0 := hiso c d
    have hB : dotProduct w (qMatQ.mulVec x) = 0 := by
      rw [hQ_eval] at hsum hwQ hxQ
      rw [hB_eval]
      simp only [Pi.add_apply] at hsum
      linarith
    have hw0' : w 0 = 0 := hw0
    rw [hB_eval, hw0', hw1, hw2, hw3] at hB
    have hmul : w 4 * x 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hw4
  have hu0 : u 0 = 0 := by simpa using hall0 1 0
  have hv0 : v 0 = 0 := by simpa using hall0 0 1
  have ⟨hu1, hu2, hu3⟩ := hzero0 u hu0 (by simpa using hiso 1 0)
  have ⟨hv1, hv2, hv3⟩ := hzero0 v hv0 (by simpa using hiso 0 1)
  -- Now u and v are both multiples of e₄, contradicting linear independence!
  have hdep : (v 4) • u + (-(u 4)) • v = 0 := by
    ext i
    fin_cases i
    · simp [hu0, hv0]
    · simp [hu1, hv1]
    · simp [hu2, hv2]
    · simp [hu3, hv3]
    · simp; ring
  have hlin := Fintype.linearIndependent_iff.mp hli ![v 4, -(u 4)] (by
    simpa [Fin.sum_univ_two] using hdep)
  have hv4 : v 4 = 0 := hlin 0
  have hv_zero : v = 0 := by
    ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3, hv4]
  exact hcomb_ne 0 1 (Or.inr one_ne_zero) (by simp [hv_zero])

-- =========================================================================
-- Part 3: uQ properties
-- =========================================================================

private lemma uQ_props (a b c : ℝ) :
    (uQ a b c)ᵀ * qMatR * uQ a b c = qMatR ∧
    (uQ a b c).det = 1 ∧
    (uQ a b c - 1) ^ 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;>
      simp [uQ, qMatR, qMat, Matrix.map] <;> ring
  · -- Upper unitriangular 5×5 matrix has det = 1
    have htri : (uQ a b c).BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [uQ]
    rw [Matrix.det_of_upperTriangular htri]
    simp [Fin.prod_univ_five, uQ]
  · rw [pow_succ, pow_succ, pow_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;>
      simp [uQ]

private lemma uQ_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    uQ a₁ b₁ c₁ * uQ a₂ b₂ c₂ = uQ (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp [uQ] <;> ring

private lemma uQ_int_iff (a b c : ℝ) :
    (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
      M.map (Int.castRingHom ℝ) = uQ a b c) ↔
    (∃ m n k : ℤ, a = m ∧ b = n ∧ c = k) := by
  constructor
  · rintro ⟨M, _, _, hmap⟩
    refine ⟨M 1 4, M 2 4, M 3 4, ?_, ?_, ?_⟩
    · have := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℝ => X 1 4) hmap
      simpa [uQ] using this.symm
    · have := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℝ => X 2 4) hmap
      simpa [uQ] using this.symm
    · have := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℝ => X 3 4) hmap
      simpa [uQ] using this.symm
  · rintro ⟨m, n, k, rfl, rfl, rfl⟩
    let M : Matrix (Fin 5) (Fin 5) ℤ :=
      ![![1, -2 * m, -2 * n, 6 * k, -m ^ 2 - n ^ 2 + 3 * k ^ 2],
        ![0, 1, 0, 0, m],
        ![0, 0, 1, 0, n],
        ![0, 0, 0, 1, k],
        ![0, 0, 0, 0, 1]]
    refine ⟨M, ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;>
        simp [M, qMat] <;> ring
    · have htri : M.BlockTriangular id := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [M]
      rw [Matrix.det_of_upperTriangular htri]
      simp [Fin.prod_univ_five, M]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, uQ, Matrix.map] <;> ring

-- =========================================================================
-- Part 4: Full real unipotent radical recovers (L, W) via Eichler transvections
-- =========================================================================

private noncomputable def B_R (x y : Fin 5 → ℝ) : ℝ :=
  dotProduct x (qMatR.mulVec y)

private lemma B_R_symm (x y : Fin 5 → ℝ) : B_R x y = B_R y x := by
  simp [B_R, qMatR, qMat, Matrix.map, dotProduct, mulVec, Fin.sum_univ_five]
  ring

private lemma B_R_add_left (x y z : Fin 5 → ℝ) : B_R (x + y) z = B_R x z + B_R y z := by
  simp [B_R, add_dotProduct]

private lemma B_R_add_right (x y z : Fin 5 → ℝ) : B_R x (y + z) = B_R x y + B_R x z := by
  simp [B_R, mulVec_add, dotProduct_add]

private lemma B_R_smul_left (c : ℝ) (x y : Fin 5 → ℝ) : B_R (c • x) y = c * B_R x y := by
  simp [B_R, smul_dotProduct]

private lemma B_R_smul_right (c : ℝ) (x y : Fin 5 → ℝ) : B_R x (c • y) = c * B_R x y := by
  simp [B_R, mulVec_smul, dotProduct_smul]

private lemma qMatR_mulVec_injective : Function.Injective (qMatR.mulVec) := by
  intro x y hxy
  ext i
  fin_cases i
  · have := congrArg (fun v : Fin 5 → ℝ => v 4) hxy
    simpa [qMatR, qMat, Matrix.map, mulVec, dotProduct, Fin.sum_univ_five] using this
  · have := congrArg (fun v : Fin 5 → ℝ => v 1) hxy
    simp [qMatR, qMat, Matrix.map, mulVec, dotProduct, Fin.sum_univ_five] at this
    exact this
  · have := congrArg (fun v : Fin 5 → ℝ => v 2) hxy
    simp [qMatR, qMat, Matrix.map, mulVec, dotProduct, Fin.sum_univ_five] at this
    exact this
  · have := congrArg (fun v : Fin 5 → ℝ => v 3) hxy
    simp [qMatR, qMat, Matrix.map, mulVec, dotProduct, Fin.sum_univ_five] at this
    exact this
  · have := congrArg (fun v : Fin 5 → ℝ => v 0) hxy
    simpa [qMatR, qMat, Matrix.map, mulVec, dotProduct, Fin.sum_univ_five] using this

private lemma B_R_nondeg (x : Fin 5 → ℝ) (h : ∀ y, B_R x y = 0) : x = 0 := by
  have hqx : qMatR.mulVec x = 0 := by
    ext i
    have hi := h (Pi.single i 1)
    rw [B_R_symm] at hi
    simpa [B_R, dotProduct_single] using hi
  exact qMatR_mulVec_injective (by rw [hqx, mulVec_zero])

-- Eichler transvection E(u, w)(x) = x + B(w, x) u - B(u, x) w - (1/2) B(w, w) B(u, x) u
private noncomputable def eichlerLin (u w : Fin 5 → ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x := x + (B_R w x) • u - (B_R u x) • w - ((1 / 2 : ℝ) * B_R w w * B_R u x) • u
  map_add' x y := by
    ext i
    simp [B_R_add_right]
    ring
  map_smul' c x := by
    ext i
    simp [B_R_smul_right]
    ring

private noncomputable def eichlerMat (u w : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  LinearMap.toMatrix' (eichlerLin u w)

private lemma eichlerMat_mulVec (u w x : Fin 5 → ℝ) :
    (eichlerMat u w).mulVec x =
      x + (B_R w x) • u - (B_R u x) • w - ((1 / 2 : ℝ) * B_R w w * B_R u x) • u := by
  rw [eichlerMat, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

private lemma eichlerMat_ortho (u w : Fin 5 → ℝ) (hu : B_R u u = 0) (huw : B_R u w = 0) :
    (eichlerMat u w)ᵀ * qMatR * eichlerMat u w = qMatR := by
  have hpres : ∀ x y : Fin 5 → ℝ,
      B_R ((eichlerMat u w).mulVec x) ((eichlerMat u w).mulVec y) = B_R x y := by
    intro x y
    rw [eichlerMat_mulVec, eichlerMat_mulVec]
    have hwu : B_R w u = 0 := by rw [B_R_symm]; exact huw
    have hsub_l : ∀ a b c : Fin 5 → ℝ, B_R (a - b) c = B_R a c - B_R b c := by
      intro a b c; simp [B_R, sub_dotProduct]
    have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
      intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
    simp only [hsub_l, hsub_r, B_R_add_left, B_R_add_right, B_R_smul_left, B_R_smul_right,
      hu, huw, hwu, mul_zero, zero_mul, sub_zero, add_zero]
    rw [B_R_symm x u, B_R_symm x w]
    ring
  ext i j
  have hij := hpres (Pi.single i 1) (Pi.single j 1)
  have hL : B_R ((eichlerMat u w).mulVec (Pi.single i 1)) ((eichlerMat u w).mulVec (Pi.single j 1)) =
      ((eichlerMat u w)ᵀ * qMatR * eichlerMat u w) i j := by
    simp only [B_R, dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; ext a; congr 1; ext b; ring
  have hR : B_R (Pi.single i 1) (Pi.single j 1) = qMatR i j := by
    simp [B_R, Matrix.mulVec_single, dotProduct_single]
  rw [← hL, ← hR, hij]

private lemma eichlerMat_det (u w : Fin 5 → ℝ) (hu : B_R u u = 0) (huw : B_R u w = 0) :
    (eichlerMat u w).det = 1 := by
  -- N = eichlerMat u w - 1 satisfies N^3 = 0, so det (1 + N) = 1?
  -- Even simpler: eichlerMat u (t • w) is a continuous path from 1 to eichlerMat u w
  -- with det^2 = 1 (from ortho), so det = 1 by connectedness of [0, 1]!
  -- Actually, even simpler without topology: eichlerMat u (w / 2) * eichlerMat u (w / 2) = eichlerMat u w!
  -- So det(eichlerMat u w) = (det(eichlerMat u (w / 2)))^2 ≥ 0, and det^2 = 1 ⇒ det = 1!!
  have hhalf : eichlerMat u ((1 / 2 : ℝ) • w) * eichlerMat u ((1 / 2 : ℝ) • w) = eichlerMat u w := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, eichlerMat_mulVec, eichlerMat_mulVec, eichlerMat_mulVec]
    have hwu : B_R w u = 0 := by rw [B_R_symm]; exact huw
    have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
      intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
    ext k
    simp only [hsub_r, B_R_add_right, B_R_smul_left, B_R_smul_right,
      hu, huw, hwu, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdet_sq : (eichlerMat u w).det ^ 2 = 1 := by
    have h := congrArg Matrix.det (eichlerMat_ortho u w hu huw)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
    have hqdet : qMatR.det ≠ 0 := by
      let qInv : Matrix (Fin 5) (Fin 5) ℝ :=
        ![![0, 0, 0, 0, 1],
          ![0, (1 : ℝ) / 2, 0, 0, 0],
          ![0, 0, (1 : ℝ) / 2, 0, 0],
          ![0, 0, 0, -(1 : ℝ) / 6, 0],
          ![1, 0, 0, 0, 0]]
      have hmul1 : qMatR * qInv = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_five]
        fin_cases i <;> fin_cases j <;>
          simp [qMatR, qMat, qInv, Matrix.map] <;> norm_num
      intro h0
      have h1 : (qMatR * qInv).det = 1 := by rw [hmul1, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hmul : (eichlerMat u w).det ^ 2 * qMatR.det = 1 * qMatR.det := by
      calc
        (eichlerMat u w).det ^ 2 * qMatR.det
            = (eichlerMat u w).det * qMatR.det * (eichlerMat u w).det := by ring
        _ = qMatR.det := h
        _ = 1 * qMatR.det := (one_mul _).symm
    exact mul_right_cancel₀ hqdet hmul
  have hdet_nonneg : 0 ≤ (eichlerMat u w).det := by
    rw [← hhalf, Matrix.det_mul]
    exact mul_self_nonneg _
  nlinarith

private lemma eichlerMat_mem_minParabolicUnip (v₁ v₂ w : Fin 5 → ℝ)
    (hv1 : B_R v₁ v₁ = 0) (hv12 : B_R v₁ v₂ = 0) (hw1 : B_R v₁ w = 0) :
    eichlerMat v₁ w ∈ minParabolicUnip v₁ v₂ := by
  have hwu1 : B_R w v₁ = 0 := by rw [B_R_symm]; exact hw1
  refine ⟨eichlerMat_ortho v₁ w hv1 hw1, eichlerMat_det v₁ w hv1 hw1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eichlerMat_mulVec, hwu1, hv1]
    simp
  · refine ⟨B_R w v₂, ?_⟩
    rw [eichlerMat_mulVec, hv12]
    simp
  · intro x hx1 _
    refine ⟨B_R w x, 0, ?_⟩
    rw [eichlerMat_mulVec, show B_R v₁ x = 0 from hx1]
    simp
  · intro x hx1
    rw [eichlerMat_mulVec, show B_R v₁ x = 0 from hx1]
    simp only [mul_zero, zero_smul, sub_zero, add_sub_cancel_left]
    constructor
    · change B_R v₁ (B_R w x • v₁) = 0
      rw [B_R_smul_right, hv1, mul_zero]
    · change B_R v₂ (B_R w x • v₁) = 0
      rw [B_R_smul_right, B_R_symm v₂ v₁, hv12, mul_zero]
  · intro x
    rw [eichlerMat_mulVec]
    have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
      intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
    change B_R v₁ ((x + B_R w x • v₁ - B_R v₁ x • w - (1 / 2 * B_R w w * B_R v₁ x) • v₁) - x) = 0
    simp only [hsub_r, B_R_add_right, B_R_smul_right, hv1, hw1]
    ring

private lemma part4 (v₁ v₂ : Fin 5 → ℝ)
    (hli : LinearIndependent ℝ ![v₁, v₂])
    (hiso : ∀ a b : ℝ, dotProduct (a • v₁ + b • v₂) (qMatR.mulVec (a • v₁ + b • v₂)) = 0) :
    (∀ x : Fin 5 → ℝ, (∀ g ∈ minParabolicUnip v₁ v₂, g.mulVec x = x) ↔
      ∃ c : ℝ, x = c • v₁) ∧
    (∀ x : Fin 5 → ℝ,
      (∀ g ∈ minParabolicUnip v₁ v₂, ∃ c : ℝ, g.mulVec x - x = c • v₁) ↔
      ∃ c₁ c₂ : ℝ, x = c₁ • v₁ + c₂ • v₂) := by
  have hv1 : B_R v₁ v₁ = 0 := by simpa [B_R] using hiso 1 0
  have hv2 : B_R v₂ v₂ = 0 := by simpa [B_R] using hiso 0 1
  have hv12 : B_R v₁ v₂ = 0 := by
    have h11 : B_R (v₁ + v₂) (v₁ + v₂) = 0 := by simpa [B_R] using hiso 1 1
    rw [B_R_add_left, B_R_add_right, B_R_add_right, hv1, hv2, B_R_symm v₂ v₁] at h11
    linarith
  have hv1_ne : v₁ ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, h0])
    exact one_ne_zero (this 0)
  have hlin_comb : ∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have := Fintype.linearIndependent_iff.mp hli ![a, b] (by simpa [Fin.sum_univ_two] using h)
    exact ⟨this 0, this 1⟩
  -- For any x, if B(v₁, x) = 0 and B(w, x) = 0 for all w ∈ v₁⊥, then x ∈ ℝ v₁!
  have hperp_v1 : ∀ x : Fin 5 → ℝ, (∀ w : Fin 5 → ℝ, B_R v₁ w = 0 → B_R w x = 0) →
      ∃ c : ℝ, x = c • v₁ := by
    intro x hx
    -- Pick u with B(v₁, u) ≠ 0
    have hex_u : ∃ u : Fin 5 → ℝ, B_R v₁ u ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv1_ne (B_R_nondeg v₁ h)
    rcases hex_u with ⟨u, hu⟩
    let c : ℝ := B_R u x / B_R v₁ u
    refine ⟨c, ?_⟩
    apply sub_eq_zero.mp
    apply B_R_nondeg
    intro y
    rw [B_R_symm]
    let w : Fin 5 → ℝ := y - (B_R v₁ y / B_R v₁ u) • u
    have hw1 : B_R v₁ w = 0 := by
      have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
        intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
      rw [hsub_r, B_R_smul_right]
      field_simp [hu]
      ring
    have hwx : B_R w x = 0 := hx w hw1
    have hsub_l : ∀ a b c : Fin 5 → ℝ, B_R (a - b) c = B_R a c - B_R b c := by
      intro a b c; simp [B_R, sub_dotProduct]
    have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
      intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
    rw [hsub_l, B_R_smul_left] at hwx
    rw [hsub_r, B_R_smul_right, B_R_symm y v₁]
    dsimp [c]
    field_simp [hu] at hwx ⊢
    linarith
  -- Similarly, if B(w, x) = 0 for all w ∈ {v₁, v₂}⊥, then x ∈ span {v₁, v₂}!
  have hperp_v12 : ∀ x : Fin 5 → ℝ,
      (∀ w : Fin 5 → ℝ, B_R v₁ w = 0 → B_R v₂ w = 0 → B_R w x = 0) →
      ∃ c₁ c₂ : ℝ, x = c₁ • v₁ + c₂ • v₂ := by
    intro x hx
    -- Pick u₁ with B(v₁, u₁) ≠ 0, and u₂ ∈ v₁⊥ with B(v₂, u₂) ≠ 0
    have hex_u1 : ∃ u₁ : Fin 5 → ℝ, B_R v₁ u₁ ≠ 0 := by
      by_contra h; push_neg at h; exact hv1_ne (B_R_nondeg v₁ h)
    rcases hex_u1 with ⟨u₁, hu1⟩
    have hex_u2 : ∃ u₂ : Fin 5 → ℝ, B_R v₁ u₂ = 0 ∧ B_R v₂ u₂ ≠ 0 := by
      by_contra h
      push_neg at h
      obtain ⟨c, hc⟩ := hperp_v1 v₂ (fun w hw => by rw [B_R_symm]; exact h w hw)
      have := hlin_comb (-c) 1 (by simp [hc])
      exact one_ne_zero this.2
    rcases hex_u2 with ⟨u₂, hu2_1, hu2_2⟩
    let c₂ : ℝ := B_R u₂ x / B_R v₂ u₂
    let c₁ : ℝ := (B_R u₁ x - c₂ * B_R u₁ v₂) / B_R v₁ u₁
    refine ⟨c₁, c₂, ?_⟩
    apply sub_eq_zero.mp
    apply B_R_nondeg
    intro y
    rw [B_R_symm]
    let y₁ : Fin 5 → ℝ := y - (B_R v₁ y / B_R v₁ u₁) • u₁
    have hy1_1 : B_R v₁ y₁ = 0 := by
      have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
        intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
      rw [hsub_r, B_R_smul_right]; field_simp [hu1]; ring
    let w : Fin 5 → ℝ := y₁ - (B_R v₂ y₁ / B_R v₂ u₂) • u₂
    have hw1 : B_R v₁ w = 0 := by
      have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
        intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
      rw [hsub_r, B_R_smul_right, hy1_1, hu2_1]; ring
    have hw2 : B_R v₂ w = 0 := by
      have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
        intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
      rw [hsub_r, B_R_smul_right]; field_simp [hu2_2]; ring
    have hwx : B_R w x = 0 := hx w hw1 hw2
    have hsub_l : ∀ a b c : Fin 5 → ℝ, B_R (a - b) c = B_R a c - B_R b c := by
      intro a b c; simp [B_R, sub_dotProduct]
    have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
      intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
    simp only [w, y₁, hsub_l, hsub_r, B_R_add_right, B_R_smul_left, B_R_smul_right,
      B_R_symm y v₁, B_R_symm y v₂, B_R_symm v₂ u₁] at hwx ⊢
    dsimp [c₁, c₂]
    field_simp [hu1, hu2_2] at hwx ⊢
    linarith
  constructor
  · -- First equivalence: fixed by all g ∈ minParabolicUnip v₁ v₂ ↔ x ∈ ℝ v₁
    intro x
    constructor
    · intro hfix
      -- First show B_R v₁ x = 0 using eichlerMat v₁ v₂
      have hx1 : B_R v₁ x = 0 := by
        have h := hfix (eichlerMat v₁ v₂) (eichlerMat_mem_minParabolicUnip v₁ v₂ v₂ hv1 hv12 hv12)
        rw [eichlerMat_mulVec, hv2] at h
        have hsub : (B_R v₂ x) • v₁ + (-(B_R v₁ x)) • v₂ = 0 := by
          ext i
          have hi := congrArg (fun v : Fin 5 → ℝ => v i) h
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            mul_zero, zero_mul, sub_zero] at hi ⊢
          linarith
        exact neg_eq_zero.mp (hlin_comb _ _ hsub).2
      apply hperp_v1 x
      intro w hw1
      have h := hfix (eichlerMat v₁ w) (eichlerMat_mem_minParabolicUnip v₁ v₂ w hv1 hv12 hw1)
      rw [eichlerMat_mulVec, hx1] at h
      have hsmul : (B_R w x) • v₁ = 0 := by
        ext i
        have hi := congrArg (fun v : Fin 5 → ℝ => v i) h
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_smul,
          sub_zero] at hi ⊢
        linarith
      exact (smul_eq_zero.mp hsmul).resolve_right hv1_ne
    · rintro ⟨c, rfl⟩ g hg
      rw [Matrix.mulVec_smul, hg.2.2.1]
  · -- Second equivalence: g x - x ∈ ℝ v₁ for all g ∈ minParabolicUnip ↔ x ∈ span {v₁, v₂}
    intro x
    constructor
    · intro hmod
      -- First show B_R v₁ x = 0 using eichlerMat v₁ v₂
      have hx1 : B_R v₁ x = 0 := by
        obtain ⟨c, hc⟩ := hmod (eichlerMat v₁ v₂)
          (eichlerMat_mem_minParabolicUnip v₁ v₂ v₂ hv1 hv12 hv12)
        rw [eichlerMat_mulVec, hv2] at hc
        have hsub : (B_R v₂ x - c) • v₁ + (-(B_R v₁ x)) • v₂ = 0 := by
          ext i
          have hi := congrArg (fun v : Fin 5 → ℝ => v i) hc
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            mul_zero, zero_mul, sub_zero] at hi ⊢
          linarith
        exact neg_eq_zero.mp (hlin_comb _ _ hsub).2
      -- Now for any w ∈ {v₁, v₂}⊥, we need B_R w x = 0!
      -- Use eichlerMat v₂ w! First check eichlerMat v₂ w ∈ minParabolicUnip v₁ v₂!
      apply hperp_v12 x
      intro w hw1 hw2
      have hmem : eichlerMat v₂ w ∈ minParabolicUnip v₁ v₂ := by
        have hwu2 : B_R w v₂ = 0 := by rw [B_R_symm]; exact hw2
        have hv21 : B_R v₂ v₁ = 0 := by rw [B_R_symm]; exact hv12
        have hwu1 : B_R w v₁ = 0 := by rw [B_R_symm]; exact hw1
        refine ⟨eichlerMat_ortho v₂ w hv2 hw2, eichlerMat_det v₂ w hv2 hw2, ?_, ?_, ?_, ?_, ?_⟩
        · rw [eichlerMat_mulVec, hwu1, hv21]; simp
        · refine ⟨0, ?_⟩; rw [eichlerMat_mulVec, hwu2, hv2]; simp
        · intro y _ hy2
          refine ⟨0, B_R w y, ?_⟩
          rw [eichlerMat_mulVec, show B_R v₂ y = 0 from hy2]; simp
        · intro y hy1
          rw [eichlerMat_mulVec]
          have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
            intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
          constructor
          · change B_R v₁ ((y + B_R w y • v₂ - B_R v₂ y • w - (1 / 2 * B_R w w * B_R v₂ y) • v₂) - y) = 0
            simp only [hsub_r, B_R_add_right, B_R_smul_right, hv12, hw1]; ring
          · change B_R v₂ ((y + B_R w y • v₂ - B_R v₂ y • w - (1 / 2 * B_R w w * B_R v₂ y) • v₂) - y) = 0
            simp only [hsub_r, B_R_add_right, B_R_smul_right, hv2, hw2]; ring
        · intro y
          rw [eichlerMat_mulVec]
          have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
            intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
          change B_R v₁ ((y + B_R w y • v₂ - B_R v₂ y • w - (1 / 2 * B_R w w * B_R v₂ y) • v₂) - y) = 0
          simp only [hsub_r, B_R_add_right, B_R_smul_right, hv12, hw1]; ring
      obtain ⟨c, hc⟩ := hmod (eichlerMat v₂ w) hmem
      rw [eichlerMat_mulVec] at hc
      -- Apply B_R v₂ to hc? No: if B_R v₂ x = 0, then (B_R w x) • v₂ = c • v₁ ⇒ B_R w x = 0!
      -- Wait: what if B_R v₂ x ≠ 0? We can first show B_R v₂ x = 0!
      -- Actually, for w = 0 that doesn't help, so let's show B_R v₂ x = 0 using a w ∈ {v₁, v₂}⊥ with w ∉ span {v₁, v₂}!
      -- Wait: if B_R v₂ x ≠ 0, then hc says (B_R w x - (1/2) B(w,w) B(v₂,x)) • v₂ - B(v₂,x) • w = c • v₁,
      -- so w ∈ span {v₁, v₂}!
      -- Let's check: does EVERY w ∈ {v₁, v₂}⊥ lie in span {v₁, v₂}? No, {v₁, v₂}⊥ has dim 3 > 2!
      -- Even simpler: if w ∉ span {v₁, v₂}, then B_R v₂ x = 0!
      -- And once B_R v₂ x = 0, hc gives (B_R w x) • v₂ = c • v₁, so B_R w x = 0 for ALL w ∈ {v₁, v₂}⊥!
      have hx2 : B_R v₂ x = 0 := by
        -- Pick w₀ ∈ {v₁, v₂}⊥ \ span {v₁, v₂}!
        by_contra hx2_ne
        -- Then every w' ∈ {v₁, v₂}⊥ lies in span {v₁, v₂}!
        -- That means for every w' ∈ {v₁, v₂}⊥, B_R w' w' = 0!
        -- Wait: we can just show ∃ w₀ ∈ {v₁, v₂}⊥ with w₀ ∉ span {v₁, v₂} by dim counting,
        -- OR simpler: apply hperp_v12 to show every w' ∈ {v₁, v₂}⊥ is in span {v₁, v₂},
        -- then for any y ∈ ℝ^5, B_R w' y = 0 for all w' ∈ {v₁, v₂}⊥? No, that's only if y ∈ {v₁, v₂}⊥.
        -- Even simpler: if every w' ∈ {v₁, v₂}⊥ is in span {v₁, v₂}, then {v₁, v₂}⊥ ≤ span {v₁, v₂},
        -- so dim({v₁, v₂}⊥) ≤ 2. But {v₁, v₂}⊥ = ker (fun y => (B_R v₁ y, B_R v₂ y)) : ℝ^5 →ₗ ℝ^2,
        -- so finrank({v₁, v₂}⊥) ≥ 5 - 2 = 3! Contradiction!
        let f : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
          { toFun := fun y => ![B_R v₁ y, B_R v₂ y]
            map_add' := fun a b => by ext i; fin_cases i <;> simp [B_R_add_right]
            map_smul' := fun r a => by ext i; fin_cases i <;> simp [B_R_smul_right] }
        have hker_le : LinearMap.ker f ≤ Submodule.span ℝ ({v₁, v₂} : Set (Fin 5 → ℝ)) := by
          intro w' hw'
          have hw'1 : B_R v₁ w' = 0 := by
            have := congrArg (fun v : Fin 2 → ℝ => v 0) hw'; simpa [f] using this
          have hw'2 : B_R v₂ w' = 0 := by
            have := congrArg (fun v : Fin 2 → ℝ => v 1) hw'; simpa [f] using this
          have hmem' : eichlerMat v₂ w' ∈ minParabolicUnip v₁ v₂ := by
            have hwu2' : B_R w' v₂ = 0 := by rw [B_R_symm]; exact hw'2
            have hv21 : B_R v₂ v₁ = 0 := by rw [B_R_symm]; exact hv12
            have hwu1' : B_R w' v₁ = 0 := by rw [B_R_symm]; exact hw'1
            refine ⟨eichlerMat_ortho v₂ w' hv2 hw'2, eichlerMat_det v₂ w' hv2 hw'2, ?_, ?_, ?_, ?_, ?_⟩
            · rw [eichlerMat_mulVec, hwu1', hv21]; simp
            · refine ⟨0, ?_⟩; rw [eichlerMat_mulVec, hwu2', hv2]; simp
            · intro y _ hy2
              refine ⟨0, B_R w' y, ?_⟩
              rw [eichlerMat_mulVec, show B_R v₂ y = 0 from hy2]; simp
            · intro y _
              rw [eichlerMat_mulVec]
              have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
                intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
              constructor
              · change B_R v₁ ((y + B_R w' y • v₂ - B_R v₂ y • w' - (1 / 2 * B_R w' w' * B_R v₂ y) • v₂) - y) = 0
                simp only [hsub_r, B_R_add_right, B_R_smul_right, hv12, hw'1]; ring
              · change B_R v₂ ((y + B_R w' y • v₂ - B_R v₂ y • w' - (1 / 2 * B_R w' w' * B_R v₂ y) • v₂) - y) = 0
                simp only [hsub_r, B_R_add_right, B_R_smul_right, hv2, hw'2]; ring
            · intro y
              rw [eichlerMat_mulVec]
              have hsub_r : ∀ a b c : Fin 5 → ℝ, B_R a (b - c) = B_R a b - B_R a c := by
                intro a b c; simp [B_R, mulVec_sub, dotProduct_sub]
              change B_R v₁ ((y + B_R w' y • v₂ - B_R v₂ y • w' - (1 / 2 * B_R w' w' * B_R v₂ y) • v₂) - y) = 0
              simp only [hsub_r, B_R_add_right, B_R_smul_right, hv12, hw'1]; ring
          obtain ⟨c', hc'⟩ := hmod (eichlerMat v₂ w') hmem'
          rw [eichlerMat_mulVec] at hc'
          have hw'_eq : w' = ((-c' / B_R v₂ x) • v₁) +
              (((B_R w' x - (1 / 2) * B_R w' w' * B_R v₂ x) / B_R v₂ x) • v₂) := by
            ext i
            have hi := congrArg (fun v : Fin 5 → ℝ => v i) hc'
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            field_simp [hx2_ne]
            linarith
          rw [hw'_eq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert v₁ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        have hdim_ker : 3 ≤ Module.finrank ℝ (LinearMap.ker f) := by
          have hrank : Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker f) =
              Module.finrank ℝ (Fin 5 → ℝ) := by
            rw [← LinearEquiv.finrank_eq f.quotKerEquivRange]
            exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
          have hdom : Module.finrank ℝ (Fin 5 → ℝ) = 5 := by simp
          have hcod : Module.finrank ℝ (LinearMap.range f) ≤ 2 := by
            calc
              Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
                Submodule.finrank_le _
              _ = 2 := by simp
          omega
        have hdim_span : Module.finrank ℝ (Submodule.span ℝ ({v₁, v₂} : Set (Fin 5 → ℝ))) ≤ 2 := by
          calc
            Module.finrank ℝ (Submodule.span ℝ ({v₁, v₂} : Set (Fin 5 → ℝ)))
                ≤ ({v₁, v₂} : Finset (Fin 5 → ℝ)).card := by
                  simpa using finrank_span_le_card ({v₁, v₂} : Set (Fin 5 → ℝ))
            _ ≤ 2 := by exact Finset.card_le_two
        have hle := Submodule.finrank_mono hker_le
        omega
      rw [hx2] at hc
      have hsub : (-c) • v₁ + (B_R w x) • v₂ = 0 := by
        ext i
        have hi := congrArg (fun v : Fin 5 → ℝ => v i) hc
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          mul_zero, zero_smul, sub_zero] at hi ⊢
        linarith
      exact (hlin_comb _ _ hsub).2
    · rintro ⟨c₁, c₂, rfl⟩ g hg
      obtain ⟨c, hc⟩ := hg.2.2.2.1
      refine ⟨c₂ * c, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hg.2.2.1]
      ext i
      have hi := congrArg (fun v : Fin 5 → ℝ => v i) hc
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      calc
        c₁ * v₁ i + c₂ * (g *ᵥ v₂) i - (c₁ * v₁ i + c₂ * v₂ i)
            = c₂ * ((g *ᵥ v₂) i - v₂ i) := by ring
        _ = c₂ * (c * v₁ i) := by rw [hi]
        _ = c₂ * c * v₁ i := by ring

-- =========================================================================
-- Part 5: Obstruction — rational fixed-point spaces give a 2D isotropic ℚ-subspace
-- =========================================================================

-- Helper: if u₁, ..., u_k ∈ ℚ^5 are ℚ-linearly independent, their images in ℝ^5 are ℝ-linearly independent.
private lemma rat_li_to_real_li {k : ℕ} (b : Fin k → Fin 5 → ℚ)
    (hli : LinearIndependent ℚ b) :
    LinearIndependent ℝ (fun j : Fin k => fun i : Fin 5 => (b j i : ℝ)) := by
  -- Extend b to a basis of Fin 5 → ℚ!
  have hle : k ≤ 5 := by
    have := hli.fintype_card_le_finrank
    simpa using this
  -- Use Fintype.linearIndependent_iff: if ∑ c_j • b_j = 0 in ℝ^5,
  -- take a ℚ-linear functional φ_m : (Fin 5 → ℚ) →ₗ[ℚ] ℚ with φ_m (b_j) = δ_{m j}!
  -- Such φ_m exists because b is ℚ-linearly independent!
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  -- Build φ : (Fin 5 → ℚ) →ₗ[ℚ] ℚ with φ (b j) = if j = m then 1 else 0
  let B := Module.Basis.span hli
  let f_span : Submodule.span ℚ (Set.range b) →ₗ[ℚ] ℚ :=
    B.constr ℚ (fun j => if j = m then (1 : ℚ) else 0)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend f_span
  -- Represent φ as dotProduct with r : Fin 5 → ℚ
  let r : Fin 5 → ℚ := fun i => φ (Pi.single i 1)
  have hφ_eq : ∀ u : Fin 5 → ℚ, φ u = dotProduct r u := by
    intro u
    have hu : u = ∑ i : Fin 5, u i • Pi.single i (1 : ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    simp [dotProduct, r, mul_comm]
  have hrb : ∀ j : Fin k, dotProduct r (b j) = if j = m then 1 else 0 := by
    intro j
    rw [← hφ_eq]
    have hmem : b j ∈ Submodule.span ℚ (Set.range b) := Submodule.subset_span ⟨j, rfl⟩
    have h1 : φ (b j) = f_span ⟨b j, hmem⟩ := by
      have := LinearMap.congr_fun hφ ⟨b j, hmem⟩
      simpa using this
    rw [h1]
    have hBj : B j = ⟨b j, hmem⟩ := by simp [B, Module.Basis.span_apply]
    rw [← hBj, Module.Basis.constr_basis]
  -- Now take dotProduct of hc with (fun i => (r i : ℝ))!
  have hdot : dotProduct (fun i => (r i : ℝ)) (∑ j : Fin k, c j • fun i : Fin 5 => (b j i : ℝ)) = 0 := by
    rw [hc, dotProduct_zero]
  rw [dotProduct_sum] at hdot
  have hterm : ∀ j : Fin k,
      dotProduct (fun i => (r i : ℝ)) (c j • fun i : Fin 5 => (b j i : ℝ)) =
        if j = m then c j else 0 := by
    intro j
    rw [dotProduct_smul, smul_eq_mul]
    have hcast : dotProduct (fun i => (r i : ℝ)) (fun i => (b j i : ℝ)) =
        ((dotProduct r (b j) : ℚ) : ℝ) := by
      simp [dotProduct]
    rw [hcast, hrb j]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hdot
  exact hdot

private def ratOrth (S : Set (Fin 5 → ℚ)) : Submodule ℚ (Fin 5 → ℚ) where
  carrier := {u : Fin 5 → ℚ | ∀ r ∈ S, dotProduct r u = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := fun hu hv r hr => by rw [dotProduct_add, hu r hr, hv r hr, add_zero]
  smul_mem' := fun c u hu r hr => by rw [dotProduct_smul, hu r hr, smul_zero]

-- Helper: for any set S of rational rows, the ℚ-orthogonal complement has the same finrank as the ℝ-orthogonal complement.
private lemma finrank_rat_orth_ge (S : Set (Fin 5 → ℚ)) (W : Submodule ℝ (Fin 5 → ℝ))
    (hW : ∀ x : Fin 5 → ℝ, x ∈ W ↔ ∀ r ∈ S, dotProduct (fun i => (r i : ℝ)) x = 0) :
    Module.finrank ℝ W ≤ Module.finrank ℚ (ratOrth S) := by
  let UQ : Submodule ℚ (Fin 5 → ℚ) := Submodule.span ℚ S
  let k : ℕ := Module.finrank ℚ UQ
  let b : Module.Basis (Fin k) ℚ UQ := Module.finBasis ℚ UQ
  let bVec : Fin k → Fin 5 → ℚ := fun j => (b j).1
  have hb_li : LinearIndependent ℚ bVec :=
    b.linearIndependent.map' UQ.subtype (Submodule.ker_subtype UQ)
  have hb_li_R : LinearIndependent ℝ (fun j : Fin k => fun i : Fin 5 => (bVec j i : ℝ)) :=
    rat_li_to_real_li bVec hb_li
  -- Map fQ : (Fin 5 → ℚ) →ₗ[ℚ] (Fin k → ℚ) and fR : (Fin 5 → ℝ) →ₗ[ℝ] (Fin k → ℝ)
  let fQ : (Fin 5 → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun u j => dotProduct (bVec j) u
      map_add' := fun u v => by ext j; simp [dotProduct_add]
      map_smul' := fun c u => by ext j; simp [dotProduct_smul] }
  let fR : (Fin 5 → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x j => dotProduct (fun i => (bVec j i : ℝ)) x
      map_add' := fun x y => by ext j; simp [dotProduct_add]
      map_smul' := fun c x => by ext j; simp [dotProduct_smul] }
  -- ker fQ ≤ {u | ∀ r ∈ S, dotProduct r u = 0}
  have hkerQ_eq : LinearMap.ker fQ = ratOrth S := by
    ext u
    simp only [LinearMap.mem_ker, ratOrth, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro hu r hr
      have hrU : r ∈ UQ := Submodule.subset_span hr
      have hrepr : r = ∑ j : Fin k, b.repr ⟨r, hrU⟩ j • bVec j := by
        have hsum : (∑ j : Fin k, b.repr ⟨r, hrU⟩ j • b j : UQ).1 = r :=
          congrArg Subtype.val (b.sum_repr ⟨r, hrU⟩)
        exact hsum.symm.trans (AddSubmonoidClass.coe_finset_sum _ _)
      rw [hrepr, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_dotProduct, smul_eq_mul]
      have hj : dotProduct (bVec j) u = 0 := congrArg (fun v : Fin k → ℚ => v j) hu
      rw [hj, mul_zero]
    · intro hu
      ext j
      change dotProduct (bVec j) u = 0
      have hjU : bVec j ∈ UQ := (b j).2
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hjU
      · intro r hr; exact hu r hr
      · exact zero_dotProduct u
      · intro x y _ _ hx hy; rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx; rw [smul_dotProduct, hx, smul_zero]
  -- W ≤ ker fR
  have hW_le : W ≤ LinearMap.ker fR := by
    intro x hx
    rw [hW] at hx
    ext j
    change dotProduct (fun i => (bVec j i : ℝ)) x = 0
    have hjU : bVec j ∈ UQ := (b j).2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hjU
    · intro r hr; exact hx r hr
    · simp [zero_dotProduct]
    · intro y z _ _ hy hz
      have hadd : (fun i => ((y + z) i : ℝ)) = (fun i => (y i : ℝ)) + (fun i => (z i : ℝ)) := by
        ext i; simp
      rw [hadd, add_dotProduct, hy, hz, add_zero]
    · intro c y _ hy
      have hsmul : (fun i => ((c • y) i : ℝ)) = (c : ℝ) • (fun i => (y i : ℝ)) := by
        ext i; simp
      rw [hsmul, smul_dotProduct, hy, smul_zero]
  -- fR is surjective because hb_li_R is linearly independent!
  have hfR_surj : Function.Surjective fR := by
    intro y
    let BR := Module.Basis.span hb_li_R
    let g_span : Submodule.span ℝ (Set.range (fun j : Fin k => fun i : Fin 5 => (bVec j i : ℝ))) →ₗ[ℝ] ℝ :=
      BR.constr ℝ y
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend g_span
    refine ⟨fun i => φ (Pi.single i 1), ?_⟩
    ext j
    have hmem : (fun i => (bVec j i : ℝ)) ∈
        Submodule.span ℝ (Set.range (fun j : Fin k => fun i : Fin 5 => (bVec j i : ℝ))) :=
      Submodule.subset_span ⟨j, rfl⟩
    have h1 : φ (fun i => (bVec j i : ℝ)) = y j := by
      have h2 := LinearMap.congr_fun hφ (BR j)
      have h3 : g_span (BR j) = y j := Module.Basis.constr_basis BR ℝ y j
      have h4 : (BR j).1 = fun i => (bVec j i : ℝ) := by simp [BR, Module.Basis.span_apply]
      simpa [h4, h3] using h2
    rw [← h1]
    have hdecomp : (fun i => (bVec j i : ℝ)) = ∑ i : Fin 5, (bVec j i : ℝ) • Pi.single i (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp]
    rw [map_sum]
    simp [fR, dotProduct]
  have hdim_kerR : Module.finrank ℝ (LinearMap.ker fR) = 5 - k := by
    have hrank : Module.finrank ℝ (LinearMap.range fR) + Module.finrank ℝ (LinearMap.ker fR) =
        Module.finrank ℝ (Fin 5 → ℝ) := by
      rw [← LinearEquiv.finrank_eq fR.quotKerEquivRange]
      exact Submodule.finrank_quotient_add_finrank (LinearMap.ker fR)
    have hrange : Module.finrank ℝ (LinearMap.range fR) = k := by
      rw [LinearMap.range_eq_top.mpr hfR_surj]; simp
    have hdom : Module.finrank ℝ (Fin 5 → ℝ) = 5 := by simp
    omega
  have hdim_kerQ : 5 - k ≤ Module.finrank ℚ (LinearMap.ker fQ) := by
    have hrank : Module.finrank ℚ (LinearMap.range fQ) + Module.finrank ℚ (LinearMap.ker fQ) =
        Module.finrank ℚ (Fin 5 → ℚ) := by
      rw [← LinearEquiv.finrank_eq fQ.quotKerEquivRange]
      exact Submodule.finrank_quotient_add_finrank (LinearMap.ker fQ)
    have hrange : Module.finrank ℚ (LinearMap.range fQ) ≤ k := by
      calc
        Module.finrank ℚ (LinearMap.range fQ) ≤ Module.finrank ℚ (Fin k → ℚ) :=
          Submodule.finrank_le _
        _ = k := by simp
    have hdom : Module.finrank ℚ (Fin 5 → ℚ) = 5 := by simp
    omega
  have hW_dim : Module.finrank ℝ W ≤ 5 - k := by
    rw [← hdim_kerR]
    exact Submodule.finrank_mono hW_le
  rw [← hkerQ_eq]
  omega

private lemma part5 (v₁ v₂ : Fin 5 → ℝ)
    (hli : LinearIndependent ℝ ![v₁, v₂])
    (hiso : ∀ a b : ℝ, dotProduct (a • v₁ + b • v₂) (qMatR.mulVec (a • v₁ + b • v₂)) = 0) :
    ¬ ((∀ x : Fin 5 → ℝ,
          (∀ g ∈ minParabolicUnip v₁ v₂,
            (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
              M.map (Int.castRingHom ℝ) = g) → g.mulVec x = x) ↔
          ∃ c : ℝ, x = c • v₁) ∧
       (∀ x : Fin 5 → ℝ,
          (∀ g ∈ minParabolicUnip v₁ v₂,
            (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
              M.map (Int.castRingHom ℝ) = g) → ∃ c : ℝ, g.mulVec x - x = c • v₁) ↔
          ∃ c₁ c₂ : ℝ, x = c₁ • v₁ + c₂ • v₂)) := by
  rintro ⟨hL, hW⟩
  let GoodM : Set (Matrix (Fin 5) (Fin 5) ℤ) :=
    {M | Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧ M.map (Int.castRingHom ℝ) ∈ minParabolicUnip v₁ v₂}
  -- Step 1: L = ℝ v₁ is defined by rational rows S₁ = { (M - 1) j | M ∈ GoodM, j : Fin 5 }
  let S₁ : Set (Fin 5 → ℚ) :=
    {r | ∃ (M : Matrix (Fin 5) (Fin 5) ℤ), M ∈ GoodM ∧ ∃ j : Fin 5,
      r = fun i => (((M - 1) j i : ℤ) : ℚ)}
  let L_R : Submodule ℝ (Fin 5 → ℝ) := Submodule.span ℝ ({v₁} : Set (Fin 5 → ℝ))
  have hL_orth : ∀ x : Fin 5 → ℝ, x ∈ L_R ↔ ∀ r ∈ S₁, dotProduct (fun i => (r i : ℝ)) x = 0 := by
    intro x
    have hmem : x ∈ L_R ↔ ∃ c : ℝ, x = c • v₁ := by
      rw [Submodule.mem_span_singleton]
      exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩
    rw [hmem, ← hL x]
    constructor
    · rintro hx r ⟨M, hM, j, rfl⟩
      have hMx := hx (M.map (Int.castRingHom ℝ)) hM.2.2 ⟨M, hM.1, hM.2.1, rfl⟩
      have hj := congrArg (fun v : Fin 5 → ℝ => v j) hMx
      have hdot : dotProduct (fun i => ((((M - 1) j i : ℤ) : ℚ) : ℝ)) x =
          ((M.map (Int.castRingHom ℝ)).mulVec x) j - x j := by
        simp [dotProduct, mulVec, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
          apply_ite (Int.cast (R := ℚ)), apply_ite (Rat.cast (K := ℝ))]
      rw [hdot, hj, sub_self]
    · rintro hx g hg ⟨M, hMq, hMdet, rfl⟩
      ext j
      have hj := hx (fun i => (((M - 1) j i : ℤ) : ℚ)) ⟨M, ⟨hMq, hMdet, hg⟩, j, rfl⟩
      have hdot : dotProduct (fun i => ((((M - 1) j i : ℤ) : ℚ) : ℝ)) x =
          ((M.map (Int.castRingHom ℝ)).mulVec x) j - x j := by
        simp [dotProduct, mulVec, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
          apply_ite (Int.cast (R := ℚ)), apply_ite (Rat.cast (K := ℝ))]
      rw [hdot] at hj
      linarith
  have hv1_ne : v₁ ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, h0])
    exact one_ne_zero (this 0)
  have hL_dim : Module.finrank ℝ L_R = 1 := finrank_span_singleton hv1_ne
  have hLQ_dim : 1 ≤ Module.finrank ℚ (ratOrth S₁) := by
    rw [← hL_dim]; exact finrank_rat_orth_ge S₁ L_R hL_orth
  -- Extract a nonzero rational vector u₁ with (u₁ : ℝ^5) ∈ L_R
  have hLQ_ne : ∃ u₁ : Fin 5 → ℚ, u₁ ≠ 0 ∧ ∀ r ∈ S₁, dotProduct r u₁ = 0 := by
    by_contra h
    push_neg at h
    have hsub : Subsingleton (ratOrth S₁) := by
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
      apply Subtype.ext
      have ha0 : a = 0 := by by_contra hne; exact (h a hne).elim fun r ⟨hr, hne'⟩ => hne' (ha r hr)
      have hb0 : b = 0 := by by_contra hne; exact (h b hne).elim fun r ⟨hr, hne'⟩ => hne' (hb r hr)
      show a = b
      rw [ha0, hb0]
    have h0 : Module.finrank ℚ (ratOrth S₁) = 0 := Module.finrank_zero_of_subsingleton
    omega
  rcases hLQ_ne with ⟨u₁, hu1_ne, hu1_orth⟩
  have hu1_in_L : (fun i => (u₁ i : ℝ)) ∈ L_R := by
    rw [hL_orth]
    intro r hr
    have hcast : dotProduct (fun i => (r i : ℝ)) (fun i => (u₁ i : ℝ)) =
        ((dotProduct r u₁ : ℚ) : ℝ) := by simp [dotProduct]
    rw [hcast, hu1_orth r hr]; simp
  rw [Submodule.mem_span_singleton] at hu1_in_L
  rcases hu1_in_L with ⟨c0, hc0⟩
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc0
    apply hu1_ne
    ext i
    have hi : (u₁ i : ℝ) = 0 := (congrArg (fun v : Fin 5 → ℝ => v i) hc0).symm
    exact Rat.cast_eq_zero.mp hi
  -- Step 2: W = span_ℝ {v₁, v₂} is defined by rational rows S₂!
  -- A vector y ∈ ℝ^5 lies in ℝ v₁ = ℝ u₁ iff for all a ∈ ℚ^5 with dotProduct a u₁ = 0, dotProduct a y = 0!
  have hmem_L_iff : ∀ y : Fin 5 → ℝ, (∃ c : ℝ, y = c • v₁) ↔
      ∀ a : Fin 5 → ℚ, dotProduct a u₁ = 0 → dotProduct (fun i => (a i : ℝ)) y = 0 := by
    intro y
    constructor
    · rintro ⟨c, rfl⟩ a ha
      have hv1_eq : v₁ = c0⁻¹ • (fun i => (u₁ i : ℝ)) := by
        rw [← hc0, inv_smul_smul₀ hc0_ne]
      rw [hv1_eq, smul_smul, dotProduct_smul, smul_eq_mul]
      have hcast : dotProduct (fun i => (a i : ℝ)) (fun i => (u₁ i : ℝ)) =
          ((dotProduct a u₁ : ℚ) : ℝ) := by simp [dotProduct]
      rw [hcast, ha]; simp
    · intro hy
      -- Pick k0 with u₁ k0 ≠ 0
      have hex_k : ∃ k0 : Fin 5, u₁ k0 ≠ 0 := by
        by_contra h; push_neg at h; exact hu1_ne (funext h)
      rcases hex_k with ⟨k0, hk0⟩
      refine ⟨(y k0 / (u₁ k0 : ℝ)) * c0, ?_⟩
      ext i
      let a : Fin 5 → ℚ := u₁ k0 • Pi.single i 1 - u₁ i • Pi.single k0 1
      have ha : dotProduct a u₁ = 0 := by
        simp [a, sub_dotProduct, smul_dotProduct, single_dotProduct, mul_comm]
      have hay := hy a ha
      have hcalc : dotProduct (fun j => (a j : ℝ)) y = (u₁ k0 : ℝ) * y i - (u₁ i : ℝ) * y k0 := by
        simp only [a, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          Rat.cast_sub, mul_ite, mul_one, mul_zero, sub_mul, Finset.sum_sub_distrib,
          apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      rw [hcalc] at hay
      have hk0R : (u₁ k0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hk0
      have hvi : c0 * v₁ i = (u₁ i : ℝ) := congrArg (fun v : Fin 5 → ℝ => v i) hc0
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        y i = (y k0 / (u₁ k0 : ℝ)) * (u₁ i : ℝ) := by field_simp [hk0R]; linarith
        _ = (y k0 / (u₁ k0 : ℝ)) * (c0 * v₁ i) := by rw [hvi]
        _ = (y k0 / (u₁ k0 : ℝ) * c0) * v₁ i := by ring
  let S₂ : Set (Fin 5 → ℚ) :=
    {r | ∃ (M : Matrix (Fin 5) (Fin 5) ℤ) (a : Fin 5 → ℚ),
      M ∈ GoodM ∧ dotProduct a u₁ = 0 ∧
      r = ((M - 1).map (Int.castRingHom ℚ))ᵀ.mulVec a}
  let W_R : Submodule ℝ (Fin 5 → ℝ) := Submodule.span ℝ ({v₁, v₂} : Set (Fin 5 → ℝ))
  have hW_orth : ∀ x : Fin 5 → ℝ, x ∈ W_R ↔ ∀ r ∈ S₂, dotProduct (fun i => (r i : ℝ)) x = 0 := by
    intro x
    have hmemW : x ∈ W_R ↔ ∃ c₁ c₂ : ℝ, x = c₁ • v₁ + c₂ • v₂ := by
      simp only [W_R, Submodule.mem_span_pair]
      constructor
      · rintro ⟨c₁, c₂, h⟩; exact ⟨c₁, c₂, h.symm⟩
      · rintro ⟨c₁, c₂, h⟩; exact ⟨c₁, c₂, h.symm⟩
    rw [hmemW, ← hW x]
    constructor
    · rintro hx r ⟨M, a, hM, ha, rfl⟩
      have hMx := hx (M.map (Int.castRingHom ℝ)) hM.2.2 ⟨M, hM.1, hM.2.1, rfl⟩
      have hdot_a := (hmem_L_iff _).mp hMx a ha
      have hrew : dotProduct (fun i => ((((M - 1).map (Int.castRingHom ℚ))ᵀ.mulVec a) i : ℝ)) x =
          dotProduct (fun i => (a i : ℝ)) ((M.map (Int.castRingHom ℝ)).mulVec x - x) := by
        simp [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, sub_mul, mul_sub,
          Finset.sum_sub_distrib, Matrix.one_apply]
        rw [Finset.sum_comm]
        congr 1; ext i; congr 1; ext j; ring
      rw [hrew, hdot_a]
    · rintro hx g hg ⟨M, hMq, hMdet, rfl⟩
      rw [hmem_L_iff]
      intro a ha
      have hr := hx _ ⟨M, a, ⟨hMq, hMdet, hg⟩, ha, rfl⟩
      have hrew : dotProduct (fun i => ((((M - 1).map (Int.castRingHom ℚ))ᵀ.mulVec a) i : ℝ)) x =
          dotProduct (fun i => (a i : ℝ)) ((M.map (Int.castRingHom ℝ)).mulVec x - x) := by
        simp [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, sub_mul, mul_sub,
          Finset.sum_sub_distrib, Matrix.one_apply]
        rw [Finset.sum_comm]
        congr 1; ext i; congr 1; ext j; ring
      rwa [← hrew]
  have hW_dim : Module.finrank ℝ W_R = 2 := by
    have hrange : Set.range ![v₁, v₂] = ({v₁, v₂} : Set (Fin 5 → ℝ)) := by
      ext y; simp [or_comm]
    rw [show W_R = Submodule.span ℝ (Set.range ![v₁, v₂]) from
      congrArg (Submodule.span ℝ) hrange.symm]
    simpa using finrank_span_eq_card hli
  let WQ : Submodule ℚ (Fin 5 → ℚ) := ratOrth S₂
  have hWQ_dim : 2 ≤ Module.finrank ℚ WQ := by
    rw [← hW_dim]; exact finrank_rat_orth_ge S₂ W_R hW_orth
  let bWQ := Module.finBasis ℚ WQ
  let q₁ : Fin 5 → ℚ := (bWQ ⟨0, by omega⟩).1
  let q₂ : Fin 5 → ℚ := (bWQ ⟨1, by omega⟩).1
  have hq_li : LinearIndependent ℚ ![q₁, q₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h01 : (⟨0, by omega⟩ : Fin (Module.finrank ℚ WQ)) ≠ ⟨1, by omega⟩ := by
      intro h; simp at h
    have hcomb : c 0 • bWQ ⟨0, by omega⟩ + c 1 • bWQ ⟨1, by omega⟩ = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_two, q₁, q₂] using hc
    have hlin := Fintype.linearIndependent_iff.mp bWQ.linearIndependent
      (fun j => if j = ⟨0, by omega⟩ then c 0 else if j = ⟨1, by omega⟩ then c 1 else 0)
      (by
        have hsum : ∑ j : Fin (Module.finrank ℚ WQ),
            (if j = ⟨0, by omega⟩ then c 0 else if j = ⟨1, by omega⟩ then c 1 else 0) • bWQ j =
            c 0 • bWQ ⟨0, by omega⟩ + c 1 • bWQ ⟨1, by omega⟩ := by
          rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ h01]
          · simp [h01.symm]
          · intro j _ hj
            simp [hj.1, hj.2]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, hcomb])
    fin_cases i
    · simpa using hlin ⟨0, by omega⟩
    · have h10 : (⟨1, by omega⟩ : Fin (Module.finrank ℚ WQ)) ≠ ⟨0, by omega⟩ := h01.symm
      simpa [h10] using hlin ⟨1, by omega⟩
  apply part2_no_2d
  refine ⟨q₁, q₂, hq_li, fun a b => ?_⟩
  have hq_in_W : (fun i => ((a • q₁ + b • q₂) i : ℝ)) ∈ W_R := by
    rw [hW_orth]
    intro r hr
    have hmem : a • q₁ + b • q₂ ∈ WQ :=
      WQ.add_mem (WQ.smul_mem a (bWQ ⟨0, by omega⟩).2) (WQ.smul_mem b (bWQ ⟨1, by omega⟩).2)
    have hcast : dotProduct (fun i => (r i : ℝ)) (fun i => ((a • q₁ + b • q₂) i : ℝ)) =
        ((dotProduct r (a • q₁ + b • q₂) : ℚ) : ℝ) := by simp [dotProduct]
    rw [hcast, hmem r hr]; simp
  have hmemW : ∃ c₁ c₂ : ℝ, (fun i => ((a • q₁ + b • q₂) i : ℝ)) = c₁ • v₁ + c₂ • v₂ := by
    simp only [W_R, Submodule.mem_span_pair] at hq_in_W
    rcases hq_in_W with ⟨c₁, c₂, h⟩
    exact ⟨c₁, c₂, h.symm⟩
  rcases hmemW with ⟨c₁, c₂, hceq⟩
  have hisoR : dotProduct (fun i => ((a • q₁ + b • q₂) i : ℝ))
      (qMatR.mulVec (fun i => ((a • q₁ + b • q₂) i : ℝ))) = 0 := by
    rw [hceq]; exact hiso c₁ c₂
  have hcastQ : ((dotProduct (a • q₁ + b • q₂) (qMatQ.mulVec (a • q₁ + b • q₂)) : ℚ) : ℝ) =
      dotProduct (fun i => ((a • q₁ + b • q₂) i : ℝ))
        (qMatR.mulVec (fun i => ((a • q₁ + b • q₂) i : ℝ))) := by
    simp only [qMatQ, qMatR, dotProduct, mulVec, Fin.sum_univ_five,
      Rat.cast_add, Rat.cast_mul]
    rfl
  rw [hisoR] at hcastQ
  exact_mod_cast hcastQ

end OMA.S_mo_442621

theorem OMA.solution : type_of% @OMA.S_mo_442621.main := by
  refine ⟨OMA.S_mo_442621.part1, ?_, OMA.S_mo_442621.part2_no_2d,
    OMA.S_mo_442621.uQ_props, OMA.S_mo_442621.uQ_mul, OMA.S_mo_442621.uQ_int_iff, ?_,
    OMA.S_mo_442621.part4, OMA.S_mo_442621.part5⟩
  · refine ⟨![1, 0, 0, 0, 0], ?_, ?_⟩
    · intro h0
      have := congrArg (fun v : Fin 5 → ℚ => v 0) h0
      norm_num at this
    · simp [OMA.S_mo_442621.qMatQ, OMA.S_mo_442621.qMat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five]
      rfl
  · intro h1
    have := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 1 4) h1
    simp [OMA.S_mo_442621.uQ, Matrix.one_apply] at this
