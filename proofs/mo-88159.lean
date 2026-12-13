import OMAStatements.S_mo_88159
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

theorem x214w2_chain {k : ℕ} (σ : Fin k → MvPolynomial (Fin k) ℝ) (m : Fin k)
    (P : MvPolynomial (Fin k) ℝ) :
    pderiv m (aeval σ P) = ∑ i : Fin k, pderiv m (σ i) * aeval σ (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, pderiv_X, map_add, mul_add,
      Finset.sum_add_distrib, hp]
    simp [Pi.single_apply, Finset.mul_sum]
    ring_nf

theorem x214w2_lin {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i m : Fin k) :
    pderiv m (∑ j : Fin k, C (A i j) * X j : MvPolynomial (Fin k) ℝ) = C (A i m) := by
  simp [map_sum, Pi.single_apply]

theorem x214w2_first {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (m : Fin k)
    (P : MvPolynomial (Fin k) ℝ) :
    pderiv m (aeval (fun i : Fin k => ∑ j : Fin k, C (A i j) * X j) P) =
      ∑ i : Fin k, C (A i m) * aeval (fun i : Fin k => ∑ j : Fin k, C (A i j) * X j) (pderiv i P) := by
  rw [x214w2_chain]
  simp only [x214w2_lin]

theorem OMA.solution : type_of% @OMA.S_mo_88159.main := by
  intro k Q P
  set A := Q.1 with hA
  have hQ : A * A.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).1 Q.2
  have hQ' : ∀ i l : Fin k, ∑ m : Fin k, A i m * A l m = if i = l then 1 else 0 := by
    intro i l
    have := congrFun (congrFun hQ i) l
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.transpose_apply] using this
  set σ : Fin k → MvPolynomial (Fin k) ℝ := fun i => ∑ j : Fin k, C (A i j) * X j with hσ
  unfold OMA.S_mo_88159.laplacian OMA.S_mo_88159.orthAct
  rw [← hA, ← hσ, map_sum]
  calc ∑ m : Fin k, pderiv m (pderiv m (aeval σ P))
      = ∑ m : Fin k, ∑ i : Fin k, ∑ l : Fin k,
          (C (A i m * A l m)) * aeval σ (pderiv l (pderiv i P)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [x214w2_first, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pderiv_C_mul, x214w2_first, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul]; ring
    _ = ∑ i : Fin k, ∑ l : Fin k, ∑ m : Fin k,
          (C (A i m * A l m)) * aeval σ (pderiv l (pderiv i P)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ i : Fin k, ∑ l : Fin k,
          C (if i = l then (1 : ℝ) else 0) * aeval σ (pderiv l (pderiv i P)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_mul, ← map_sum, hQ']
    _ = ∑ i : Fin k, aeval σ (pderiv i (pderiv i P)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [apply_ite C]
