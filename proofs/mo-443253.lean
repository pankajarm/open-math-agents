import OMAStatements.S_mo_443253
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214W6C

open Matrix

theorem cs {n : ℕ} (v w : Fin n → ℝ) : (dotProduct v w) ^ 2 ≤ dotProduct v v * dotProduct w w := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  simp only [dotProduct, ← pow_two]
  exact h

theorem dsn {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem inj_of_ell {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ ξ : Fin n → ℝ, c * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ)) :
    Function.Injective A.mulVec ∧ IsUnit A.det := by
  have hi : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 : A.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have h1 := h (x - y)
    rw [h0, dotProduct_zero] at h1
    have h2 : dotProduct (x - y) (x - y) ≤ 0 := by
      by_contra hne
      push Not at hne
      have := mul_pos hc hne
      linarith
    have h3 : dotProduct (x - y) (x - y) = 0 := le_antisymm h2 (dsn _)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h3)
  exact ⟨hi, (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)⟩

end OMA.X214W6C

open OMA.X214W6C in
theorem OMA.solution : type_of% @OMA.S_mo_443253.main := by
  intro n A c hc h
  obtain ⟨hi, hu⟩ := inj_of_ell A c hc h
  refine ⟨hi, hu, ?_, ?_⟩
  · intro ξ
    have hx := dsn ξ
    have hcs := cs ξ (A.mulVec ξ)
    have hA := h ξ
    have key : c ^ 2 * dotProduct ξ ξ ≤ dotProduct (A.mulVec ξ) (A.mulVec ξ) := by
      rcases hx.lt_or_eq with hpos | hzero
      · have h1 : (c * dotProduct ξ ξ) ^ 2 ≤ (dotProduct ξ (A.mulVec ξ)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc.le hx) hA 2
        have h2 : dotProduct ξ ξ * (c ^ 2 * dotProduct ξ ξ) ≤
            dotProduct ξ ξ * dotProduct (A.mulVec ξ) (A.mulVec ξ) := by
          nlinarith
        exact le_of_mul_le_mul_left h2 hpos
      · rw [← hzero, mul_zero]; exact dsn _
    calc c * Real.sqrt (dotProduct ξ ξ) = Real.sqrt (c ^ 2 * dotProduct ξ ξ) := by
          rw [Real.sqrt_mul' _ hx, Real.sqrt_sq hc.le]
      _ ≤ _ := Real.sqrt_le_sqrt key
  · intro B M δ hB hδ hδM
    have hell : ∀ ξ : Fin n → ℝ,
        (c - δ * M) * dotProduct ξ ξ ≤ dotProduct ξ ((A + δ • B).mulVec ξ) := by
      intro ξ
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 := h ξ
      have h2 := hB ξ
      have h3 : -(M * dotProduct ξ ξ) ≤ dotProduct ξ (B.mulVec ξ) := by
        have := neg_abs_le (dotProduct ξ (B.mulVec ξ))
        linarith
      have h4 : δ * (-(M * dotProduct ξ ξ)) ≤ δ * dotProduct ξ (B.mulVec ξ) :=
        mul_le_mul_of_nonneg_left h3 hδ
      nlinarith
    exact ⟨hell, (inj_of_ell (A + δ • B) (c - δ * M) (by linarith) hell).2⟩
