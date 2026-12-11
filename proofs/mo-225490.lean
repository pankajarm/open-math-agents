import OMAStatements.S_mo_225490
import Mathlib

open scoped Matrix.Norms.L2Operator in
theorem OMA.blockDiag_norm_le {r n : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) :
    ‖Matrix.blockDiagonal (fun _ : Fin n => B)‖ ≤ ‖B‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  set xk : Fin n → EuclideanSpace ℂ (Fin r) := fun k => WithLp.toLp 2 (fun j => x (j, k)) with hxk
  have hx : ‖x‖ ^ 2 = ∑ k, ‖xk k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    try rfl
  have hT : ‖Matrix.toEuclideanCLM (n := Fin r × Fin n) (𝕜 := ℂ) (Matrix.blockDiagonal (fun _ : Fin n => B)) x‖ ^ 2
      = ∑ k, ‖(EuclideanSpace.equiv (Fin r) ℂ).symm (Matrix.mulVec B (WithLp.ofLp (xk k)))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.blockDiagonal_apply, hxk]
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · simp [EuclideanSpace.equiv]
      rfl
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Ne.symm hb]
    · simp
  rw [hT, mul_pow, hx, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec B (xk k)) 2

open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_225490.main := by
  intro r n hr hn A
  have key : OMA.S_mo_225490.traceFree (Matrix.blockDiagonal (fun _ : Fin n => A))
      = Matrix.blockDiagonal (fun _ : Fin n => OMA.S_mo_225490.traceFree A) := by
    unfold OMA.S_mo_225490.traceFree
    have hs : (Matrix.blockDiagonal (fun _ : Fin n => A)).trace / (Fintype.card (Fin r × Fin n) : ℂ)
        = A.trace / (Fintype.card (Fin r) : ℂ) := by
      rw [Matrix.trace_blockDiagonal]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      field_simp
    rw [hs]
    ext ⟨i, k⟩ ⟨j, k'⟩
    by_cases hk : k = k'
    · subst hk
      simp [Matrix.blockDiagonal_apply, Matrix.one_apply]
    · simp [Matrix.blockDiagonal_apply, hk]
  rw [key]
  exact OMA.blockDiag_norm_le _
