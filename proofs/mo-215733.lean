import OMAStatements.S_mo_215733
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hA r I output x
  have hdet : IsUnit A.det := by rw [hA]; exact isUnit_one
  constructor
  · intro hx
    simp only [output, Finset.mem_filter, Finset.mem_image] at hx
    obtain ⟨⟨k, -, hk⟩, hb⟩ := hx
    exact ⟨hb, k, hk⟩
  · rintro ⟨hb, k, hk⟩
    simp only [output, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨k, ?_, hk⟩, hb⟩
    have hkx : (fun i => (k i : ℝ)) = A⁻¹ *ᵥ x := by
      rw [← hk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    simp only [I, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      have : (k i : ℝ) = (A⁻¹ *ᵥ x) i := congrFun hkx i
      rw [this, Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb j)
    rw [abs_le] at hi
    constructor
    · have : ((-k i : ℤ) : ℝ) ≤ ∑ j, |A⁻¹ i j| := by push_cast; linarith
      have := Int.le_floor.mpr this
      show -⌊∑ j, |A⁻¹ i j|⌋ ≤ k i
      omega
    · exact Int.le_floor.mpr hi.2
