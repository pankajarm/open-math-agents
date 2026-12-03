import OMAStatements.S_mo_230455
import Mathlib

namespace OMA.P230455

open Matrix

theorem frob_eq_trace {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    ((OMA.S_mo_230455.frobeniusSq X : ℝ) : ℂ) = trace (Xᴴ * X) := by
  unfold OMA.S_mo_230455.frobeniusSq
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (Complex.conj_mul' _).symm

theorem frob_unitary {n : ℕ} (X U V : Matrix (Fin n) (Fin n) ℂ)
    (hU : OMA.S_mo_230455.UnitaryMatrix U) (hV : OMA.S_mo_230455.UnitaryMatrix V) :
    OMA.S_mo_230455.frobeniusSq (Uᴴ * X * V) = OMA.S_mo_230455.frobeniusSq X := by
  have h : ((OMA.S_mo_230455.frobeniusSq (Uᴴ * X * V) : ℝ) : ℂ) =
      ((OMA.S_mo_230455.frobeniusSq X : ℝ) : ℂ) := by
    rw [frob_eq_trace, frob_eq_trace]
    have : (Uᴴ * X * V)ᴴ * (Uᴴ * X * V) = Vᴴ * (Xᴴ * X * V) := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hU.2, Matrix.one_mul]
    rw [this, trace_mul_comm, Matrix.mul_assoc, hV.2, Matrix.mul_one]
  exact_mod_cast h

end OMA.P230455

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_230455.main := by
  intro n U V lams ν hU hV
  set W := Uᴴ * V with hW
  have hY : Uᴴ * (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ) * V
      = diagonal lams * W - W * diagonal ν := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hU.1, Matrix.one_mul, hW]
    simp only [Matrix.mul_assoc, hV.1, Matrix.mul_one]
  rw [← OMA.P230455.frob_unitary _ U V hU hV, hY]
  set S : Matrix (Fin n) (Fin n) ℝ := fun i j => ‖W i j‖ ^ 2 with hS
  have hWW : W * Wᴴ = 1 := by
    rw [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, hV.2, Matrix.one_mul, hU.1]
  have hWW' : Wᴴ * W = 1 := by
    rw [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU.2, Matrix.one_mul, hV.1]
  have hrow : ∀ i, ∑ j, S i j = 1 := by
    intro i
    have h := congrFun (congrFun hWW i) i
    simp only [mul_apply, conjTranspose_apply, one_apply_eq] at h
    have : ((∑ j, S i j : ℝ) : ℂ) = 1 := by
      rw [← h]; push_cast [hS]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (Complex.mul_conj' _).symm
    exact_mod_cast this
  have hcol : ∀ j, ∑ i, S i j = 1 := by
    intro j
    have h := congrFun (congrFun hWW' j) j
    simp only [mul_apply, conjTranspose_apply, one_apply_eq] at h
    have : ((∑ i, S i j : ℝ) : ℂ) = 1 := by
      rw [← h]; push_cast [hS]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Complex.conj_mul' _).symm
    exact_mod_cast this
  have hSmem : S ∈ doublyStochastic ℝ (Fin n) :=
    mem_doublyStochastic_iff_sum.2 ⟨fun i j => by positivity, hrow, hcol⟩
  obtain ⟨w, hw0, hw1, hwS⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hSmem
  let c : Fin n → Fin n → ℝ := fun i j => ‖lams i - ν j‖ ^ 2
  have hF : OMA.S_mo_230455.frobeniusSq (diagonal lams * W - W * diagonal ν)
      = ∑ i, ∑ j, c i j * S i j := by
    unfold OMA.S_mo_230455.frobeniusSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, c, hS]
    rw [show lams i * W i j - W i j * ν j = (lams i - ν j) * W i j by ring, norm_mul, mul_pow]
  rw [hF]
  let f : Equiv.Perm (Fin n) → ℝ := fun σ => ∑ i, c i (σ i)
  obtain ⟨σ0, -, hσ0⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨σ0, ?_⟩
  have key : ∑ i, ∑ j, c i j * S i j = ∑ σ, w σ * f σ := by
    rw [← hwS]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, f]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
    have : ∀ j, c i j * (w σ * Equiv.Perm.permMatrix ℝ σ i j)
        = if σ i = j then w σ * c i (σ i) else 0 := by
      intro j
      by_cases h : σ i = j
      · subst h; simp [PEquiv.toMatrix_apply, mul_comm]
      · simp [PEquiv.toMatrix_apply, h]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [key]
  calc f σ0 = ∑ σ, w σ * f σ0 := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ σ, w σ * f σ := Finset.sum_le_sum fun σ _ =>
        mul_le_mul_of_nonneg_left (hσ0 σ (Finset.mem_univ _)) (hw0 σ)
