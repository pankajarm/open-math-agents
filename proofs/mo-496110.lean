import OMAStatements.S_mo_496110
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_496110

theorem x207_part1 (K W Φ X : Type) [CommRing K] [Group W] [DecidableEq Φ]
    [MulAction W Φ] [MulAction W X]
    (l : W → ℕ) (N : W → Finset Φ) (c : Φ → X → K)
    (T : W → (X → K) → (X → K))
    (hN : ∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ →
        Disjoint (N w₂) ((N w₁).image (fun α => w₂⁻¹ • α)) ∧
        N (w₁ * w₂) = N w₂ ∪ (N w₁).image (fun α => w₂⁻¹ • α))
    (hc : ∀ (w : W) (α : Φ) (χ : X), c (w • α) (w • χ) = c α χ)
    (hT : ∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ → ∀ f : X → K, T (w₁ * w₂) f = T w₁ (T w₂ f))
    (hI : ∀ (w : W) (m f : X → K) (χ : X),
        m χ * T w f χ = T w (fun ψ => m (w • ψ) * f ψ) χ)
    (w₁ w₂ : W) (hl : l (w₁ * w₂) = l w₁ + l w₂) (f : X → K) :
    normOp N c T (w₁ * w₂) f = normOp N c T w₁ (normOp N c T w₂ f) := by
  obtain ⟨hd, hu⟩ := hN w₁ w₂ hl
  unfold normOp
  rw [hT w₁ w₂ hl]
  congr 1
  funext χ
  rw [hI w₂ (fun χ => ∏ α ∈ N w₁, c α χ)]
  congr 1
  funext ψ
  rw [hu, Finset.prod_union hd, Finset.prod_image (fun a _ b _ h => smul_left_cancel _ h)]
  have : ∀ α, c (w₂⁻¹ • α) ψ = c α (w₂ • ψ) := by
    intro α
    rw [← hc w₂ (w₂⁻¹ • α) ψ, smul_inv_smul]
  simp only [this]
  ring

theorem x207_sol : type_of% @OMA.S_mo_496110.main := by
  intro K W Φ X _ _ _ _ _ l S N c T h0 hS hdec hN1 hN hc hT1 hT hI
  have P1 := fun w₁ w₂ hl f => x207_part1 K W Φ X l N c T hN hc hT hI w₁ w₂ hl f
  refine ⟨P1, ?_⟩
  intro F hF1 hF hFS
  have key : ∀ k : ℕ, ∀ w : W, l w = k → ∀ f, F w f = normOp N c T w f := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hw f
      rcases Nat.eq_zero_or_pos (l w) with h | h
      · have := h0 w h
        subst this
        rw [hF1]
        unfold normOp
        rw [hN1, hT1]
        simp
      · obtain ⟨s, hs, w', rfl, hl⟩ := hdec w h
        have hl' : l (s * w') = l s + l w' := by rw [hS s hs]; exact hl
        rw [hF s w' hl', ih (l w') (by omega) w' rfl, hFS s hs, P1 s w' hl']
  exact fun w f => key _ w rfl f

end OMA.S_mo_496110

theorem OMA.solution : type_of% @OMA.S_mo_496110.main := OMA.S_mo_496110.x207_sol
