import OMAStatements.S_mo_226191
import Mathlib

open OMA.S_mo_226191 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_226191.main := by
  intro n h α hh
  refine ⟨fun m => ?_, fun x => ?_⟩
  · have := Finset.sum_range_sub (fun k : ℕ => 2 * Real.sqrt ((k:ℝ) * h)) m
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero,
      sub_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold weight; ring
  intro A j p
  have hlow : ∀ y : Fin (n+1) → ℝ, (kernel h y).IsLowerTriangular := by
    intro y i k hik
    have : i < k := hik
    simp [kernel, not_le.2 this]
  have hdet : ∀ y : Fin (n+1) → ℝ, (kernel h y).det = (2 * Real.sqrt h) ^ n := by
    intro y
    rw [Matrix.det_of_lowerTriangular _ (hlow y)]
    have : ∀ i : Fin n, kernel h y i i = 2 * Real.sqrt h := by
      intro i
      simp [kernel, weight]
    simp [this]
  have hu : ∀ y : Fin (n+1) → ℝ, IsUnit (kernel h y).det := by
    intro y
    rw [hdet, isUnit_iff_ne_zero]
    have := Real.sqrt_pos.2 hh
    positivity
  have solve : ∀ (M : Matrix (Fin n) (Fin n) ℝ), IsUnit M.det → ∀ b z,
      M *ᵥ z = b ↔ z = M⁻¹ *ᵥ b := by
    intro M hM b z
    constructor
    · intro e
      rw [← e, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
    · intro e
      rw [e, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  have huT : IsUnit (Aᵀ).det := by rw [det_transpose]; exact hu x
  have hst : ∀ y, kernel h y *ᵥ state h y = rhs h y := fun y =>
    (solve _ (hu y) _ _).2 rfl
  have hp : Aᵀ *ᵥ p = (fun _ => h) := (solve _ huT _ _).2 rfl
  have hdual : ∀ v : Fin n → ℝ, (fun _ => h) ⬝ᵥ v = p ⬝ᵥ (A *ᵥ v) := by
    intro v
    rw [← hp, mulVec_transpose, dotProduct_mulVec]
  have hj : A *ᵥ j = rhs h x := hst x
  refine ⟨hlow x, hdet x, fun z => solve _ (hu x) _ _, fun q => solve _ huT _ _, ?_, ?_, ?_⟩
  · constructor
    · intro H y hy
      exact H y hy _ (hst y)
    · intro H y hy z hz
      rw [(solve _ (hu y) _ _).1 hz]
      exact H y hy
  · intro y
    have e : rhs h y - rhs h x - (kernel h y - A) *ᵥ state h y = A *ᵥ (state h y - j) := by
      rw [sub_mulVec, hst, mulVec_sub, hj]; abel
    rw [e, ← hdual, dotProduct_sub]
    unfold cost
    ring
  · intro ε hε
    have key : ∀ z, cost h α x z - cost h α x j = p ⬝ᵥ (A *ᵥ z - rhs h x) := by
      intro z
      rw [← hj, ← mulVec_sub, ← hdual, dotProduct_sub]
      unfold cost
      ring
    constructor
    · set r : Fin n → ℝ := fun i => if 0 ≤ p i then ε i else -ε i with hr
      refine ⟨A⁻¹ *ᵥ (rhs h x + r), ?_, ?_⟩
      all_goals have e : A *ᵥ (A⁻¹ *ᵥ (rhs h x + r)) - rhs h x = r := by
                  rw [(solve _ (hu x) _ _).2 rfl]; abel
      · intro i
        rw [e]
        simp only [hr]
        split_ifs <;> simp [abs_of_nonneg (hε i)]
      · rw [key, e]
        have : p ⬝ᵥ r = ∑ i, |p i| * ε i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hr]
          split_ifs with hs
          · rw [abs_of_nonneg hs]
          · rw [abs_of_neg (not_le.1 hs)]; ring
        rw [this, abs_of_nonneg]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hε i)
    · rintro e ⟨z, hz, rfl⟩
      rw [key]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
