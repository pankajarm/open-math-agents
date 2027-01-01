import OMAStatements.S_mo_361517_c2
import Mathlib

namespace NatMetricC2

open Matrix

variable {d : ℕ}

/-- The reflection in the `i`-th coordinate. -/
def refl (i : Fin d) : Matrix (Fin d) (Fin d) ℝ := diagonal fun k => if k = i then -1 else 1

lemma refl_mem (i : Fin d) : refl i ∈ orthogonalGroup (Fin d) ℝ := by
  rw [mem_orthogonalGroup_iff]
  unfold refl
  rw [diagonal_transpose, diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst h; by_cases h' : a = i <;> simp [h']
  · simp [diagonal_apply_ne _ h, one_apply_ne h]

lemma swap_mem (i j : Fin d) :
    (Equiv.swap i j).permMatrix ℝ ∈ orthogonalGroup (Fin d) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel,
    permMatrix_one]

lemma scalar_of_comm (B : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ V, V ∈ orthogonalGroup (Fin d) ℝ → B = V * B * Vᵀ) (i₀ : Fin d) :
    B = B i₀ i₀ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hoff : ∀ i j, i ≠ j → B i j = 0 := by
    intro i j hij
    have := congrFun (congrFun (h (refl i) (refl_mem i)) i) j
    simp only [refl, diagonal_transpose, diagonal_mul, mul_diagonal, if_true, mul_one,
      if_neg (Ne.symm hij)] at this
    linarith
  have hdiag : ∀ j, B j j = B i₀ i₀ := by
    intro j
    have := congrFun (congrFun (h _ (swap_mem i₀ j)) i₀) i₀
    rw [transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at this
    simp only [submatrix_apply, id, Equiv.swap_inv, Equiv.symm_swap, Equiv.swap_apply_left] at this
    exact this.symm
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · simp [hoff i j hij, one_apply_ne hij]

end NatMetricC2

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_361517_c2.main := by
  refine ⟨fun n d hd Φ hΦ => ?_, fun d hd => ⟨fun M V _ => rfl, ?_⟩⟩
  · let i₀ : Fin d := ⟨0, hd⟩
    refine ⟨fun M => Φ M i₀ i₀, fun M => ?_, fun M U hU => ?_⟩
    · refine NatMetricC2.scalar_of_comm (Φ M) (fun V hV => ?_) i₀
      have := hΦ M 1 V (one_mem _) hV
      simpa using this
    · have := hΦ M U 1 hU (one_mem _)
      simp only [one_mul, transpose_one, mul_one] at this
      simp only [this]
  · let i : Fin d := ⟨0, by omega⟩
    let j : Fin d := ⟨1, by omega⟩
    refine ⟨single i i 1, fun c hc => ?_⟩
    have h1 := congrFun (congrFun hc i) i
    have h2 := congrFun (congrFun hc j) j
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    simp [hij] at h1 h2
    linarith
