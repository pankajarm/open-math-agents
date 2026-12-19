import OMAStatements.S_mo_82303
import Mathlib
-- Credit: @pankajarm

open Matrix

namespace OMA.X82303

open OMA.S_mo_82303

theorem colsum_mul_diag (M : Mat) (w : Vec) (j : Fin 4) :
    columnSum (M * diagonal w) j = ‖w j‖ * columnSum M j := by
  simp [columnSum, mul_diagonal, Finset.mul_sum, mul_comm]

theorem colsum_diag_mul (M : Mat) (w : Vec) (j : Fin 4) :
    columnSum (diagonal w * M) j = ∑ i, ‖w i‖ * ‖M i j‖ := by
  simp [columnSum, diagonal_mul]

theorem colsum_le_norm (M : Mat) (j : Fin 4) : columnSum M j ≤ normOne M :=
  Finset.le_sup' (columnSum M) (Finset.mem_univ j)

theorem colsum_nonneg (M : Mat) (j : Fin 4) : 0 ≤ columnSum M j :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem colsum_pos (T : Mat) (hT : T.det ≠ 0) (j : Fin 4) : 0 < columnSum T j := by
  rcases (colsum_nonneg T j).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hT
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg (T i j))).1 h.symm i
      (Finset.mem_univ i)
    simpa using this

theorem inv_mul_diag (B : Mat) (hB : B.det ≠ 0) (e : Vec) (he : ∀ j, e j ≠ 0) :
    (B * diagonal e)⁻¹ = diagonal (fun j => (e j)⁻¹) * B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 hB)
  calc diagonal (fun j => (e j)⁻¹) * B⁻¹ * (B * diagonal e)
      = diagonal (fun j => (e j)⁻¹) * (B⁻¹ * B) * diagonal e := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [h1, Matrix.mul_one, diagonal_mul_diagonal]
        rw [← diagonal_one]
        congr 1
        funext j
        exact inv_mul_cancel₀ (he j)

theorem cond_le (B : Mat) (hB : B.det ≠ 0) (hcol : ∀ j, columnSum B j = 1) (e : Vec)
    (he : ∀ j, e j ≠ 0) : condition B ≤ condition (B * diagonal e) := by
  have hnB : normOne B = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun j _ => (hcol j).le)
    · rw [← hcol 0]; exact colsum_le_norm B 0
  set m := normOne (B * diagonal e) with hm
  have hem : ∀ i, ‖e i‖ ≤ m := by
    intro i
    have := colsum_le_norm (B * diagonal e) i
    rwa [colsum_mul_diag, hcol, mul_one] at this
  have hepos : ∀ i, 0 < ‖e i‖ := fun i => norm_pos_iff.2 (he i)
  have mpos : 0 < m := lt_of_lt_of_le (hepos 0) (hem 0)
  unfold condition
  rw [hnB, one_mul, ← hm, inv_mul_diag B hB e he]
  apply Finset.sup'_le
  intro j _
  have h2 := colsum_le_norm (diagonal (fun j => (e j)⁻¹) * B⁻¹) j
  rw [colsum_diag_mul] at h2
  have h3 : columnSum B⁻¹ j ≤ m * ∑ i, ‖(e i)⁻¹‖ * ‖B⁻¹ i j‖ := by
    rw [columnSum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_inv, ← mul_assoc]
    have : 1 ≤ m * ‖e i‖⁻¹ := by
      rw [le_mul_inv_iff₀ (hepos i), one_mul]; exact hem i
    nlinarith [norm_nonneg (B⁻¹ i j)]
  exact h3.trans (mul_le_mul_of_nonneg_left h2 mpos.le)

end OMA.X82303

open OMA.S_mo_82303 OMA.X82303 in
theorem OMA.solution : type_of% @OMA.S_mo_82303.main := by
  intro T Jx Jy Hx Hy v A B d
  have hdetA : A.det = T.det * ∏ j, v j := by
    simp [A, det_mul, det_diagonal]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdetA, mul_eq_zero, Finset.prod_eq_zero_iff]
    simp
  · intro h u
    rw [det_mul, h, zero_mul]
  · intro hA
    rw [hdetA, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hA
    obtain ⟨hT, hv⟩ := hA
    have hv' : ∀ j, v j ≠ 0 := fun j => hv j (Finset.mem_univ j)
    have hc : ∀ j, (columnSum T j : ℂ) ≠ 0 := fun j =>
      Complex.ofReal_ne_zero.2 (colsum_pos T hT j).ne'
    have hd : ∀ j, d j ≠ 0 := fun j => mul_ne_zero (hc j) (hv' j)
    have hBc : ∀ j, columnSum B j = 1 := by
      intro j
      simp only [B, balanced]
      rw [colsum_mul_diag, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (colsum_pos T hT j)]
      exact inv_mul_cancel₀ (colsum_pos T hT j).ne'
    have hBdet : B.det ≠ 0 := by
      simp only [B, balanced, det_mul, det_diagonal]
      exact mul_ne_zero hT (Finset.prod_ne_zero_iff.2 (fun j _ => inv_ne_zero (hc j)))
    have hBA : B * diagonal d = A := by
      simp only [B, A, balanced, d, factors, Matrix.mul_assoc, diagonal_mul_diagonal]
      congr 2
      funext j
      rw [← mul_assoc, inv_mul_cancel₀ (hc j), one_mul]
    have hAB : A * diagonal (fun j => (d j)⁻¹) = B := by
      rw [← hBA, Matrix.mul_assoc, diagonal_mul_diagonal]
      have : (fun j => d j * (d j)⁻¹) = fun _ => (1 : ℂ) := by
        funext j; exact mul_inv_cancel₀ (hd j)
      rw [this, diagonal_one, Matrix.mul_one]
    refine ⟨hd, hBc, hBdet, ?_, ?_, ?_⟩
    · intro a b
      rw [mulVec_mulVec, hBA]
    · intro z b
      rw [mulVec_mulVec, hAB]
    · intro u hu
      have : A * diagonal u = B * diagonal (fun j => d j * u j) := by
        rw [← hBA, Matrix.mul_assoc, diagonal_mul_diagonal]
      rw [this]
      exact cond_le B hBdet hBc _ (fun j => mul_ne_zero (hd j) (hu j))
