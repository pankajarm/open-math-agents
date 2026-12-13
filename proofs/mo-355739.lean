import OMAStatements.S_mo_355739
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214w4E

open Matrix

lemma symm_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = A) (u v : Fin n → ℝ) :
    u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]

lemma dsn {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma cs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = A)
    (hpos : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x) (u v : Fin n → ℝ) :
    (u ⬝ᵥ A *ᵥ v) ^ 2 ≤ (u ⬝ᵥ A *ᵥ u) * (v ⬝ᵥ A *ᵥ v) := by
  have hq : ∀ t : ℝ, 0 ≤ (v ⬝ᵥ A *ᵥ v) * (t * t) + (2 * (u ⬝ᵥ A *ᵥ v)) * t
      + (u ⬝ᵥ A *ᵥ u) := by
    intro t
    have h := hpos (u + t • v)
    have hs := symm_form A hA u v
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
    rw [← hs] at h
    linarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

end OMA.X214w4E

open Matrix OMA.X214w4E in
theorem OMA.solution : type_of% @OMA.S_mo_355739.main := by
  intro n A lam hlam hA hell
  have hpos : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x := fun x => by
    have := (hell x).1
    have : 0 ≤ x ⬝ᵥ x := dsn x
    nlinarith
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := (hell v).1
    rw [hAv, dotProduct_zero] at h1
    have h2 : v ⬝ᵥ v = 0 := by
      have : 0 ≤ v ⬝ᵥ v := dsn v
      nlinarith
    exact hv (dotProduct_self_eq_zero.mp h2)
  refine ⟨hdet, ?_, ?_⟩
  · rw [Matrix.transpose_nonsing_inv, hA]
  · intro y
    set x := A⁻¹ *ᵥ y with hx
    have hAx : A *ᵥ x = y := by
      rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
    have hyx : y ⬝ᵥ A⁻¹ *ᵥ y = x ⬝ᵥ A *ᵥ x := by
      rw [← hx, hAx, dotProduct_comm]
    rw [hyx]
    set Q := x ⬝ᵥ A *ᵥ x with hQ
    set N := y ⬝ᵥ y with hN
    have hQ0 : 0 ≤ Q := hpos x
    have hN0 : 0 ≤ N := dsn y
    have hinv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
    have hlinv : 0 < lam⁻¹ := inv_pos.mpr hlam
    constructor
    · -- lower bound
      have c1 := cs A hA hpos y x
      have hB : y ⬝ᵥ A *ᵥ x = N := by rw [hAx]
      rw [hB] at c1
      have hy := (hell y).2
      have : N ^ 2 ≤ lam⁻¹ * N * Q := by
        calc N ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) * Q := c1
          _ ≤ (lam⁻¹ * N) * Q := mul_le_mul_of_nonneg_right hy hQ0
          _ = lam⁻¹ * N * Q := by ring
      rcases hN0.lt_or_eq with hNp | hNz
      · have h3 : N ≤ lam⁻¹ * Q := by
          by_contra hc
          push Not at hc
          have : lam⁻¹ * Q * N < N * N := mul_lt_mul_of_pos_right hc hNp
          nlinarith
        have := mul_le_mul_of_nonneg_left h3 hlam.le
        rw [← mul_assoc, hinv, one_mul] at this
        exact this
      · rw [← hNz]; simpa using hQ0
    · -- upper bound
      have c2 := cs (1 : Matrix (Fin n) (Fin n) ℝ) (by simp)
        (fun z => by simpa using dsn z) x y
      simp only [Matrix.one_mulVec] at c2
      have hxy : x ⬝ᵥ y = Q := by rw [hQ, hAx]
      rw [hxy] at c2
      have hx2 := (hell x).1
      have hxx : x ⬝ᵥ x ≤ lam⁻¹ * Q := by
        have := mul_le_mul_of_nonneg_left hx2 hlinv.le
        rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at this
        exact this
      have : Q ^ 2 ≤ lam⁻¹ * Q * N := by
        calc Q ^ 2 ≤ (x ⬝ᵥ x) * N := c2
          _ ≤ (lam⁻¹ * Q) * N := mul_le_mul_of_nonneg_right hxx hN0
      rcases hQ0.lt_or_eq with hQp | hQz
      · by_contra hc
        push Not at hc
        have : lam⁻¹ * N * Q < Q * Q := mul_lt_mul_of_pos_right hc hQp
        nlinarith
      · rw [← hQz]; positivity
