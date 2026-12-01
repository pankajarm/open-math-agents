import OMAStatements.S_mo_339950
import Mathlib
namespace OMA.W269

open OMA.S_mo_339950

theorem dr_iff (D : Type*) [DivisionRing D] : SumsAreSquares D ↔
      ∀ a : D, a ≠ 0 → ∀ x : D, ∃ y : D, a + x * a * x = y * a * y := by
  constructor
  · intro hS a ha x
    obtain ⟨w, hw⟩ := hS [a, a * x]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
    refine ⟨a⁻¹ * w, ?_⟩
    have h1 : a⁻¹ * w * a * (a⁻¹ * w) = a⁻¹ * w ^ 2 := by
      rw [mul_assoc (a⁻¹ * w) a, ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha, one_mul, mul_assoc, sq]
    rw [h1, ← hw]
    rw [mul_add, sq, sq, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    simp only [mul_assoc, ← mul_assoc a⁻¹ a, inv_mul_cancel₀ ha, one_mul]
  · intro h l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨z, hz⟩ := ih
      simp only [List.map_cons, List.sum_cons]
      rw [hz]
      by_cases hz0 : z = 0
      · exact ⟨x, by simp [hz0]⟩
      · obtain ⟨y, hy⟩ := h z hz0 (z⁻¹ * x)
        refine ⟨z * y, ?_⟩
        have : z * (z + z⁻¹ * x * z * (z⁻¹ * x)) = z ^ 2 + x ^ 2 := by
          rw [mul_add, sq, sq]
          congr 1
          simp only [← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
          rw [mul_assoc x z, mul_inv_cancel₀ hz0, mul_one]
        rw [add_comm, ← this, hy, sq]
        simp only [mul_assoc]

end OMA.W269

open OMA.W269 in
theorem OMA.solution : type_of% @OMA.S_mo_339950.main := by
  refine ⟨fun K _ => ?_, fun D _ => dr_iff D⟩
  rw [dr_iff K]
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h 1 one_ne_zero x
    exact ⟨y, by rw [sq, sq]; simpa using hy⟩
  · intro h a ha x
    obtain ⟨y, hy⟩ := h x
    refine ⟨y, ?_⟩
    have : y * a * y = a * y ^ 2 := by ring
    rw [this, ← hy]
    ring
