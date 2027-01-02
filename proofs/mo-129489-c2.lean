import OMAStatements.S_mo_129489_c2
import Mathlib

namespace W129489

open OMA.S_mo_129489_c2

/-- Closed form for a sum of squares of an arithmetic progression with step `2`. -/
theorem sum_sq (a : ℤ) (n : ℕ) :
    3 * ∑ k ∈ Finset.range n, (a - 2 * (k : ℤ)) ^ 2 =
      (n : ℤ) * (3 * a ^ 2 - 6 * a * ((n : ℤ) - 1) + 2 * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `6 · C(m+2, 3) = m (m+1) (m+2)`. -/
theorem six_choose (m : ℕ) : 6 * ((m + 2).choose 3 : ℤ) = (m : ℤ) * (m + 1) * (m + 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
  have hd : (m + 2).descFactorial 3 = (m + 2) * (m + 1) * m := by
    simp [Nat.descFactorial_succ]
    ring
  rw [hd] at h
  have h6 : (3 : ℕ).factorial = 6 := rfl
  rw [h6] at h
  have : ((m + 2) * (m + 1) * m : ℕ) = 6 * (m + 2).choose 3 := h
  have hz : (((m + 2) * (m + 1) * m : ℕ) : ℤ) = ((6 * (m + 2).choose 3 : ℕ) : ℤ) := by
    rw [this]
  push_cast at hz
  linarith

theorem traceForm_eq (m : ℕ) : traceForm m = 2 * ((m + 2).choose 3 : ℤ) := by
  unfold traceForm hRep
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_eq_sum_range (fun k => ((m : ℤ) - 2 * (k : ℤ)) * ((m : ℤ) - 2 * (k : ℤ)))]
  have h1 := sum_sq (m : ℤ) (m + 1)
  have h2 := six_choose m
  simp only [← sq]
  push_cast at h1
  nlinarith

theorem four_dvd (j : ℕ) : (4 : ℤ) ∣ ((2 * j + 2).choose 3 : ℤ) := by
  have h := six_choose (2 * j)
  push_cast at h
  have he : Even (j * (j + 1)) := Nat.even_mul_succ_self j
  obtain ⟨r, hr⟩ := he
  have hr' : (j : ℤ) * (j + 1) = r + r := by exact_mod_cast hr
  have key : 6 * ((2 * j + 2).choose 3 : ℤ) = 4 * ((r + r : ℤ) * (2 * j + 1)) := by
    rw [h, ← hr']; ring
  have key2 : 3 * ((2 * j + 2).choose 3 : ℤ) = 4 * ((r : ℤ) * (2 * j + 1)) := by linarith
  omega

end W129489

open OMA.S_mo_129489_c2 W129489 in
theorem OMA.solution : type_of% @OMA.S_mo_129489_c2.main := by
  have h1 : traceForm 1 = 2 := by rw [traceForm_eq]; rfl
  refine ⟨h1, fun m => by rw [traceForm_eq, h1]; ring, ?_, ?_⟩
  · apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨m, rfl⟩
      rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, h1, traceForm_eq]
      exact ⟨((m + 2).choose 3 : ℤ), by rw [smul_eq_mul]; ring⟩
    · rw [AddSubgroup.zmultiples_le]
      exact AddSubgroup.subset_closure ⟨1, rfl⟩
  · apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨m, ⟨j, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, h1, traceForm_eq]
      obtain ⟨q, hq⟩ := four_dvd j
      refine ⟨q, ?_⟩
      have : j + j + 2 = 2 * j + 2 := by ring
      rw [this, hq, smul_eq_mul]
      ring
    · rw [AddSubgroup.zmultiples_le]
      have h2 : traceForm 2 = 4 * traceForm 1 := by rw [traceForm_eq, h1]; rfl
      rw [← h2]
      exact AddSubgroup.subset_closure ⟨2, ⟨1, rfl⟩, rfl⟩
