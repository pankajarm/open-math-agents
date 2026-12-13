import OMAStatements.S_mo_250756
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_250756

noncomputable def sgn' (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

theorem sgn'_mul (r : ℝ) : sgn' r * r = |r| := by
  unfold sgn'; split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem abs_sgn' (r : ℝ) : |sgn' r| = 1 := by
  unfold sgn'; split_ifs <;> simp

theorem holder_aux (n : ℕ) (y : Fin (n + 1) → ℝ) :
      (∀ x : Fin (n + 1) → ℝ, |∑ i : Fin (n + 1), x i * y i| ≤ lOneNorm x * lInfNorm y) ∧
      (∃ x : Fin (n + 1) → ℝ, lOneNorm x = 1 ∧ |∑ i : Fin (n + 1), x i * y i| = lInfNorm y) ∧
      (∀ x : Fin (n + 1) → ℝ, (∀ i, |x i| ≤ 1) →
        |∑ i : Fin (n + 1), x i * y i| ≤ lOneNorm y) ∧
      (∃ x : Fin (n + 1) → ℝ, (∀ i, |x i| ≤ 1) ∧
        |∑ i : Fin (n + 1), x i * y i| = lOneNorm y) := by
  have hle : ∀ i, |y i| ≤ lInfNorm y := fun i =>
    Finset.le_sup' (fun i : Fin (n + 1) => |y i|) (Finset.mem_univ i)
  have tri : ∀ x : Fin (n + 1) → ℝ, |∑ i, x i * y i| ≤ ∑ i, |x i| * |y i| := fun x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    refine (tri x).trans ?_
    unfold lOneNorm
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (abs_nonneg _)
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
      (fun i : Fin (n + 1) => |y i|)
    refine ⟨fun i => if i = i0 then sgn' (y i0) else 0, ?_, ?_⟩
    · unfold lOneNorm
      rw [Finset.sum_eq_single i0]
      · simp [abs_sgn']
      · intro b _ hb; simp [hb]
      · simp
    · rw [Finset.sum_eq_single i0]
      · simp only [if_true]
        rw [sgn'_mul, lInfNorm, hi0, abs_abs]
      · intro b _ hb; simp [hb]
      · simp
  · intro x hx
    refine (tri x).trans ?_
    unfold lOneNorm
    exact Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (hx i) (abs_nonneg (y i))
      linarith
  · refine ⟨fun i => sgn' (y i), fun i => (abs_sgn' _).le, ?_⟩
    simp only [sgn'_mul]
    unfold lOneNorm
    exact abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)

end OMA.S_mo_250756

theorem OMA.solution : type_of% @OMA.S_mo_250756.main := OMA.S_mo_250756.holder_aux
