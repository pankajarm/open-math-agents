import OMAStatements.S_mo_451151
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_451151.main := by
  show (∀ α : ℂ, 0 < α.re → ∀ n : ℕ, (∏ k ∈ Finset.range n, (α + 1 + (k:ℂ))) ≠ 0) ∧ (∀ z : ℂ, ∑' n : ℕ, z ^ n / (∏ k ∈ Finset.range n, (1 + (k:ℂ))) = Complex.exp z) ∧ (∀ z : ℂ, z * ∑' n : ℕ, z ^ n / (∏ k ∈ Finset.range n, (2 + (k:ℂ))) = Complex.exp z - 1)
  have h1 : ∀ n : ℕ, (∏ k ∈ Finset.range n, (1 + (k:ℂ))) = (n.factorial : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  have h2 : ∀ n : ℕ, (∏ k ∈ Finset.range n, (2 + (k:ℂ))) = ((n+1).factorial : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n+1)]; push_cast; ring
  have he : ∀ z : ℂ, Complex.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℂ) := by
    intro z
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine ⟨?_, ?_, ?_⟩
  · intro α hα n
    rw [Finset.prod_ne_zero_iff]
    intro k _ h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · intro z
    rw [he z]
    exact tsum_congr fun n => by rw [h1]
  · intro z
    have hs : Summable (fun n : ℕ => z ^ n / (n.factorial : ℂ)) := NormedSpace.expSeries_div_summable z
    rw [he z, hs.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
    exact tsum_congr fun n => by rw [h2, pow_succ]; ring
