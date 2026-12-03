import OMAStatements.S_arxiv_2601_09122

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09122.main := by
  intro p k v
  have hlhs : (∑ a : Fin k → Fin p, |∏ j : Fin k, v (a j)|) = (∑ i : Fin p, |v i|) ^ k := by
    have h1 : ∀ a : Fin k → Fin p, |∏ j : Fin k, v (a j)| = ∏ j : Fin k, |v (a j)| :=
      fun a => Finset.abs_prod Finset.univ (fun j => v (a j))
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin p) => |v i|)]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcs : (∑ i : Fin p, |v i|) ^ 2 ≤ (p : ℝ) * ∑ i : Fin p, v i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
      (fun _ => (1 : ℝ)) (fun i => |v i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    exact h
  have hsqrt : ∑ i : Fin p, |v i| ≤ Real.sqrt (p : ℝ) * Real.sqrt (∑ i : Fin p, v i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg p)]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum_nn : 0 ≤ ∑ i : Fin p, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hpow : (∑ i : Fin p, |v i|) ^ k ≤
      (Real.sqrt (p : ℝ)) ^ k * (Real.sqrt (∑ i : Fin p, v i ^ 2)) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hsum_nn hsqrt k
  have hp_rpow : (Real.sqrt (p : ℝ)) ^ k = (p : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [hlhs, ← hp_rpow]
  exact hpow
