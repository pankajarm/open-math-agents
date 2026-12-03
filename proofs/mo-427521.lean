import OMAStatements.S_mo_427521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427521.main := by
  intro f hf N
  simp only
  set μ : ℕ → ℝ := fun m => ∫ x in Set.Icc (0 : ℝ) 1, f x * x ^ m with hμ
  set U : Matrix (Fin N) (Fin N) ℝ := fun j n => ((n.val.choose j.val : ℕ) : ℝ) * μ (n.val - j.val)
    with hU
  have hA : (fun (k n : Fin N) => ∫ x in Set.Icc (0 : ℝ) 1, f x * (x + (k.val : ℝ)) ^ n.val)
      = Matrix.vandermonde (fun k : Fin N => (k.val : ℝ)) * U := by
    ext k n
    rw [Matrix.mul_apply]
    have hpt : ∀ x : ℝ, f x * (x + (k.val : ℝ)) ^ n.val = ∑ j : Fin N,
        (k.val : ℝ) ^ j.val * (((n.val.choose j.val : ℕ) : ℝ) * (f x * x ^ (n.val - j.val))) := by
      intro x
      rw [add_comm, add_pow, Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => (k.val : ℝ) ^ j *
        (((n.val.choose j : ℕ) : ℝ) * (f x * x ^ (n.val - j))))]
      have hsub : Finset.range (n.val + 1) ⊆ Finset.range N := by
        intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro i _
        ring
      · intro i _ hi
        simp only [Finset.mem_range] at hi
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    simp_rw [hpt]
    rw [MeasureTheory.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      simp [Matrix.vandermonde, hU, hμ]
    · intro j _
      apply MeasureTheory.Integrable.const_mul
      apply MeasureTheory.Integrable.const_mul
      exact hf.mul_continuousOn (by fun_prop) isCompact_Icc
  rw [hA, Matrix.det_mul, Matrix.det_vandermonde]
  have htri : U.IsUpperTriangular := by
    intro i j hij
    simp only [id] at hij
    simp [hU, Nat.choose_eq_zero_of_lt hij]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hd : ∀ i : Fin N, U i i = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
    intro i
    simp [hU, hμ]
  simp_rw [hd]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
