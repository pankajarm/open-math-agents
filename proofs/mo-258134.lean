import OMAStatements.S_mo_258134
import Mathlib
-- Credit: @pankajarm

open scoped RealInnerProductSpace

namespace OMA.P258

theorem energy_line {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f u d : H) (t : ℝ) :
    OMA.S_mo_258134.energy f (u + t • d) = OMA.S_mo_258134.energy f u
      + t * (⟪u, d⟫ - ⟪f, d⟫) + t ^ 2 / 2 * ‖d‖ ^ 2 := by
  unfold OMA.S_mo_258134.energy
  rw [norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem part1 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (hK : Convex ℝ K) (f u : H) (hu : u ∈ K) :
    (∀ v ∈ K, ⟪f, v - u⟫ ≤ ⟪u, v - u⟫) ↔ (∀ v ∈ K, OMA.S_mo_258134.energy f u ≤ OMA.S_mo_258134.energy f v) := by
  constructor
  · intro h v hv
    have e := energy_line f u (v - u) 1
    simp only [one_smul, add_sub_cancel, one_mul, one_pow] at e
    rw [e]
    have := h v hv
    nlinarith [sq_nonneg ‖v - u‖]
  · intro h v hv
    by_contra hlt
    push Not at hlt
    set d := v - u
    set a := ⟪u, d⟫ - ⟪f, d⟫ with ha
    have ha' : a < 0 := by rw [ha]; linarith
    set N := ‖d‖ ^ 2
    have hN : 0 ≤ N := sq_nonneg _
    set t := min 1 (-a / (N + 1)) with ht
    have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ -a / (N + 1) := min_le_right _ _
    have ht3 : t * (N + 1) ≤ -a := by rwa [le_div_iff₀ (by linarith)] at ht2
    have hmem : u + t • d ∈ K := by
      have : u + t • d = (1 - t) • u + t • v := by
        simp only [d, smul_sub, sub_smul, one_smul]; abel
      rw [this]
      exact hK hu hv (by linarith) ht0.le (by ring)
    have e := energy_line f u d t
    have := h _ hmem
    rw [e] at this
    have h1 : 0 ≤ t * a + t ^ 2 / 2 * N := by linarith
    have h2 : 0 ≤ a + t / 2 * N := by
      have : 0 ≤ t * (a + t / 2 * N) := by nlinarith
      by_contra hc
      push Not at hc
      have := mul_neg_of_pos_of_neg ht0 hc
      linarith
    nlinarith

theorem part2 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (f : H) : ∀ u₁ ∈ K, ∀ u₂ ∈ K,
        (∀ v ∈ K, ⟪f, v - u₁⟫ ≤ ⟪u₁, v - u₁⟫) →
        (∀ v ∈ K, ⟪f, v - u₂⟫ ≤ ⟪u₂, v - u₂⟫) → u₁ = u₂ := by
  intro u₁ h1 u₂ h2 H1 H2
  have a := H1 u₂ h2
  have b := H2 u₁ h1
  have e : ⟪u₁ - u₂, u₁ - u₂⟫ ≤ 0 := by
    simp only [inner_sub_left, inner_sub_right] at a b ⊢
    have hc := real_inner_comm u₂ u₁
    linarith
  rw [real_inner_self_eq_norm_sq] at e
  have : ‖u₁ - u₂‖ = 0 := by nlinarith [norm_nonneg (u₁ - u₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end OMA.P258

theorem OMA.solution : type_of% @OMA.S_mo_258134.main := by
  intro H _ _ K hK f
  exact ⟨fun u hu => OMA.P258.part1 K hK f u hu, OMA.P258.part2 K f⟩
