import OMAStatements.S_mo_187527
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w1E

open OMA.S_mo_187527

theorem nrm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : E) (j : ℕ) :
    ‖((2 : ℝ) ^ (-(j : ℤ))) • ξ‖ = ‖ξ‖ / 2 ^ j := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos two_pos _), zpow_neg, zpow_natCast]
  ring

theorem nrm1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : E) (j : ℕ) :
    ‖((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ‖ = ‖ξ‖ / 2 ^ (j + 1) := by
  have : (-(j + 1 : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, nrm]

theorem sol : type_of% @OMA.S_mo_187527.main := by
  intro E _ _ φ h1 h0
  have hp1 : ∀ (j : ℕ) (ξ : E), (‖ξ‖ ≤ (2 : ℝ) ^ j ∨ (2 : ℝ) ^ (j + 2) ≤ ‖ξ‖) →
      dyadicPiece φ (j + 1) ξ = 0 := by
    intro j ξ h
    have hj : (0 : ℝ) < 2 ^ j := by positivity
    simp only [dyadicPiece]
    rcases h with h | h
    · rw [h1 _ (by rw [nrm1, div_le_one (by positivity), pow_succ]; nlinarith),
        h1 _ (by rw [nrm, div_le_one hj]; exact h)]
      simp
    · rw [h0 _ (by rw [nrm1, le_div_iff₀ (by positivity)]; rw [pow_succ, pow_succ] at h; rw [pow_succ]; nlinarith),
        h0 _ (by rw [nrm, le_div_iff₀ hj]; rw [pow_succ, pow_succ] at h; nlinarith)]
      simp
  have hp2 : ∀ (N : ℕ) (ξ : E),
      ∑ k ∈ Finset.range (N + 1), dyadicPiece φ k ξ = φ (((2 : ℝ) ^ (-(N : ℤ))) • ξ) := by
    intro N ξ
    induction N with
    | zero => simp [dyadicPiece]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [dyadicPiece]
      have : (-(N + 1 : ℤ)) = -((N + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      ring
  refine ⟨hp1, hp2, fun ξ => ?_⟩
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖ξ‖ (by norm_num : (1 : ℝ) < 2)
  have hs : HasSum (fun k => dyadicPiece φ k ξ) 1 := by
    have : HasSum (fun k => dyadicPiece φ k ξ)
        (∑ k ∈ Finset.range (M + 1), dyadicPiece φ k ξ) := hasSum_sum_of_ne_finset_zero (by
        intro k hk
        rw [Finset.mem_range, not_lt] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        apply hp1
        left
        have : (2 : ℝ) ^ M ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith)
    rw [hp2, h1 _ (by rw [nrm, div_le_one (by positivity)]; exact hM.le)] at this
    exact this
  exact ⟨hs, hs.tsum_eq⟩

end OMA.X200w1E

theorem OMA.solution : type_of% @OMA.S_mo_187527.main := OMA.X200w1E.sol
