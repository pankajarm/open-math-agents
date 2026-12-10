import OMAStatements.S_mo_336778
import Mathlib

namespace OMA.P_mo_336778
open Matrix

lemma quad {V : Type} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) (hW : W.IsSymm)
    (v : V → ℝ) :
    (v ⬝ᵥ (diagonal (fun i => ∑ j, W i j) - W) *ᵥ v) =
      (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) / 2 := by
  have hs : ∀ i j, W j i = W i j := fun i j => by
    have := congrFun (congrFun hW i) j
    simpa [Matrix.transpose_apply] using this
  have h1 : (∑ i : V, ∑ j : V, W i j * v j ^ 2) = ∑ i : V, ∑ j : V, W i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hs]
  have h2 : (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) =
      (∑ i : V, ∑ j : V, W i j * v i ^ 2) + (∑ i : V, ∑ j : V, W i j * v j ^ 2)
        - 2 * ∑ i : V, ∑ j : V, W i j * v i * v j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hd : (diagonal (fun i => ∑ j, W i j)) *ᵥ v = fun i => (∑ j, W i j) * v i := by
    funext i; exact mulVec_diagonal _ _ _
  have hL : (v ⬝ᵥ (diagonal (fun i => ∑ j, W i j) - W) *ᵥ v) =
      (∑ i : V, ∑ j : V, W i j * v i ^ 2) - ∑ i : V, ∑ j : V, W i j * v i * v j := by
    rw [sub_mulVec, dotProduct_sub, hd]
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
    · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
  rw [hL, h2, h1]; ring

end OMA.P_mo_336778

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_336778.main := by
  intro V _ _ G _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix, Nat.card_eq_fintype_card]
  · intro v
    exact G.lapMatrix_mulVec_eq_zero_iff_forall_reachable
  · intro v e h
    have := G.lapMatrix_toLinearMap₂' ℝ v
    rw [toLinearMap₂'_apply', h, dotProduct_smul, smul_eq_mul] at this
    exact this.symm
  · intro A v e
    rw [sub_mulVec, one_mulVec, sub_smul, one_smul, sub_right_inj]
  · intro W hW hpos Lw v
    have hq := OMA.P_mo_336778.quad W hW v
    refine ⟨hq, ?_, ?_⟩
    · intro h0 i j hij
      have hz : (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) = 0 := by
        have : (v ⬝ᵥ Lw *ᵥ v) = 0 := by
          show (v ⬝ᵥ (diagonal (fun i => ∑ j, W i j) - W) *ᵥ v) = 0
          simp only [Lw] at h0; rw [h0, dotProduct_zero]
        linarith
      have hnn : ∀ i j, 0 ≤ W i j * (v i - v j) ^ 2 := fun i j =>
        mul_nonneg (hpos i j) (sq_nonneg _)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => hnn i j))] at hz
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1
        (hz i (Finset.mem_univ _)) j (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
        linarith
    · intro h
      funext i
      show ((diagonal (fun i => ∑ j, W i j) - W) *ᵥ v) i = 0
      rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal]
      simp only [mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rcases (hpos i j).lt_or_eq with hl | hl
      · rw [h i j hl]; ring
      · rw [← hl]; ring
