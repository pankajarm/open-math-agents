import OMAStatements.S_mo_436256
import Mathlib
-- Credit: @pankajarm

open scoped RealInnerProductSpace

theorem OMA.umd_expand {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (c : Fin n → ℝ) (x : Fin n → H) :
    ‖∑ i, c i • x i‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪x i, x j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem OMA.umd_diag {n : ℕ} (f : Fin n → Fin n → ℝ) (h : ∀ i j, i ≠ j → f i j = 0) :
    ∑ i, ∑ j, f i j = ∑ i, f i i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hj; exact h i j (Ne.symm hj)
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem OMA.umd_wexpand {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m : ℕ}
    (c : Fin n → ℝ) (p : Fin m → ℝ) (d : Fin n → Fin m → H) :
    ∑ ω, p ω * ‖∑ i, c i • d i ω‖ ^ 2 =
      ∑ i, ∑ j, c i * c j * ∑ ω, p ω * ⟪d i ω, d j ω⟫ := by
  simp_rw [OMA.umd_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem OMA.solution : type_of% @OMA.S_mo_436256.main := by
  intro H _ _ n ε hε
  refine ⟨fun d hd => ?_, fun m p d hd => ?_⟩
  · have h1 : ‖∑ i, ε i • d i‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
      rw [OMA.umd_expand, OMA.umd_diag]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_self_eq_norm_sq, ← sq, hε, one_mul]
      · intro i j hij; rw [hd i j hij, mul_zero]
    have h2 : ‖∑ i, d i‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
      have := OMA.umd_expand (fun _ => (1 : ℝ)) d
      simp only [one_smul, one_mul] at this
      rw [this, OMA.umd_diag]
      · exact Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _
      · intro i j hij; exact hd i j hij
    exact ⟨h1, h1.trans h2.symm⟩
  · rw [OMA.umd_wexpand, OMA.umd_diag]
    · have := OMA.umd_wexpand (fun _ => (1 : ℝ)) p d
      simp only [one_smul, one_mul] at this
      rw [this, OMA.umd_diag]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sq, hε, one_mul]
      · intro i j hij; exact hd i j hij
    · intro i j hij; rw [hd i j hij, mul_zero]
