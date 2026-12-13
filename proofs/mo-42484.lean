import OMAStatements.S_mo_42484
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_42484.sol_aux (R : Type) [CommRing R] (f g : ℕ → R) (n : ℕ) :
      (∑ k ∈ Finset.range n, (f (k + 1) - f k) = f n - f 0) ∧
      (∀ G : ℕ → R, (∀ k : ℕ, G (k + 1) - G k = f k) →
        G n = G 0 + ∑ k ∈ Finset.range n, f k) ∧
      (∑ k ∈ Finset.range n, f k * (g (k + 1) - g k) =
        f n * g n - f 0 * g 0 - ∑ k ∈ Finset.range n, (f (k + 1) - f k) * g (k + 1)) ∧
      (∀ G : ℕ → R, (∀ k : ℕ, G (k + 1) = G k * f k) →
        G n = G 0 * ∏ k ∈ Finset.range n, f k) := by
  refine ⟨Finset.sum_range_sub f n, ?_, ?_, ?_⟩
  · intro G hG
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← hG m]
      ring
  · induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  · intro G hG
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, hG m, ih]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_42484.main :=
  fun R _ f g n => OMA.S_mo_42484.sol_aux R f g n
