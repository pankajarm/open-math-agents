import OMAStatements.S_mo_377690
import Mathlib
-- Credit: @pankajarm

namespace OMA.X217w1_377690

theorem parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) (f : H) :
    Summable (fun k : ℕ => (inner ℝ (b k) f) ^ 2) ∧
      ∑' k : ℕ, (inner ℝ (b k) f) ^ 2 = ‖f‖ ^ 2 := by
  have hs := b.summable_inner_mul_inner f f
  have ht := b.tsum_inner_mul_inner f f
  have heq : (fun k : ℕ => inner ℝ f (b k) * inner ℝ (b k) f) =
      fun k : ℕ => (inner ℝ (b k) f) ^ 2 := by
    funext k
    rw [real_inner_comm, sq]
  rw [heq] at hs ht
  exact ⟨hs, by rw [ht, real_inner_self_eq_norm_sq]⟩

theorem ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (h0 : lam 0 = 0) (h1 : ∀ k : ℕ, 1 ≤ k → lam 1 ≤ lam k)
    (f : H) (hf : inner ℝ (b 0) f = 0)
    (hsum : Summable (fun k : ℕ => lam k * (inner ℝ (b k) f) ^ 2)) :
    lam 1 * ‖f‖ ^ 2 ≤ ∑' k : ℕ, lam k * (inner ℝ (b k) f) ^ 2 := by
  obtain ⟨hs, ht⟩ := parseval b f
  rw [← ht, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (hs.mul_left _) hsum
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [hf, h0]
    simp
  · exact mul_le_mul_of_nonneg_right (h1 k hk) (sq_nonneg _)

theorem sharp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) :
    ∑' k : ℕ, lam k * (inner ℝ (b k) (b 1)) ^ 2 = lam 1 * ‖b 1‖ ^ 2 := by
  have ho := orthonormal_iff_ite.mp b.orthonormal
  have hn : ‖b 1‖ = 1 := b.orthonormal.1 1
  have : (fun k : ℕ => lam k * (inner ℝ (b k) (b 1)) ^ 2) = fun k => if k = 1 then lam 1 else 0 := by
    funext k
    rw [ho k 1]
    split_ifs with h
    · subst h; simp
    · simp
  rw [this, tsum_ite_eq, hn]
  simp

end OMA.X217w1_377690

theorem OMA.solution : type_of% @OMA.S_mo_377690.main := by
  intro H _ _ _ b lam h0 h1
  exact ⟨fun f hf hs => OMA.X217w1_377690.ineq b lam h0 h1 f hf hs, OMA.X217w1_377690.sharp b lam⟩
