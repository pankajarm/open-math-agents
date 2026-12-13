import OMAStatements.S_mo_234646
import Mathlib
-- Credit: @pankajarm
namespace OMA.X215w6C

theorem nat_sq_ge (i : ℕ) : (i : ℝ) ≤ ((i : ℝ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp
  · have : (1 : ℝ) ≤ i := by exact_mod_cast h
    nlinarith

theorem one_dim {c : ℝ} (hc : 0 < c) : Summable (fun k : ℤ => Real.exp (-c * ((k : ℝ)) ^ 2)) := by
  have hN : Summable (fun i : ℕ => Real.exp (-c * ((i : ℝ)) ^ 2)) :=
    Real.summable_exp_nat_mul_of_ge (f := fun i : ℕ => ((i : ℝ)) ^ 2) (by linarith) nat_sq_ge
  apply Summable.of_nat_of_neg
  · simpa using hN
  · simpa using hN

theorem prod_summable {c : ℝ} (hc : 0 < c) :
    ∀ n : ℕ, Summable (fun x : Fin n → ℤ => ∏ i, Real.exp (-c * ((x i : ℝ)) ^ 2)) := by
  intro n
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have h := (one_dim hc).mul_of_nonneg ih (fun _ => (Real.exp_pos _).le)
      (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).summable_iff]
    refine h.congr fun p => ?_
    simp [Fin.prod_univ_succ]

theorem bound (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hM : ∀ v : Fin n → ℝ, c * ∑ i : Fin n, (v i) ^ 2 ≤ dotProduct v (M.mulVec v))
    (x : Fin n → ℤ) :
    Real.exp (-(dotProduct (fun i => (x i : ℝ)) (M.mulVec (fun i => (x i : ℝ))))) ≤
      ∏ i, Real.exp (-c * ((x i : ℝ)) ^ 2) := by
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have := hM (fun i => (x i : ℝ))
  have e : ∑ i, -c * ((x i : ℝ)) ^ 2 = -(c * ∑ i, ((x i : ℝ)) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [neg_mul]
  rw [e]
  linarith

end OMA.X215w6C

theorem OMA.solution : type_of% @OMA.S_mo_234646.main := by
  intro n M ⟨c, hc, hM⟩
  exact (OMA.X215w6C.prod_summable hc n).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (OMA.X215w6C.bound n M c hM)
