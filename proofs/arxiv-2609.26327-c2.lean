import OMAStatements.S_arxiv_2609_26327_c2
import Mathlib

open OMA.S_arxiv_2609_26327_c2

private theorem cubicDeriv (a b c d x : ℝ) :
    HasDerivAt (fun t : ℝ => a * t ^ 3 + b * t ^ 2 + c * t + d) (3 * a * x ^ 2 + 2 * b * x + c) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun t : ℝ => c * t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have h := (((h1.const_mul a).add (h2.const_mul b)).add h3).add_const d
  have e : 3 * a * x ^ 2 + 2 * b * x + c = a * (3 * x ^ 2) + b * (2 * x) + c := by ring
  rw [e]
  exact h

private theorem quadDeriv (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ => a * t ^ 2 + b * t + c) (2 * a * x + b) x := by
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun t : ℝ => b * t) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  have h := ((h2.const_mul a).add h3).add_const c
  have e : 2 * a * x + b = a * (2 * x) + b := by ring
  rw [e]
  exact h

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_26327_c2.main := by
  intro δ β₁ β₂ γ₁ γ₂ α₁ α₂ hδ hβ₂ hγ₂ hα₂ hγ₁
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hβ0 : β₂ ≠ 0 := ne_of_gt hβ₂
  have hγ0 : γ₂ ≠ 0 := ne_of_gt hγ₂
  -- the cubic form of the desingularised field
  have hpoly : H δ β₁ β₂ γ₁ γ₂ α₁ α₂ = fun M : ℝ =>
      γ₁ * M ^ 3 + (β₁ - α₂ + δ * γ₁ - γ₁) * M ^ 2
        + (β₁ * δ - β₁ + α₂ - δ * γ₁ + α₁ * γ₂ / β₂) * M
        + (α₁ * γ₂ * δ / β₂ - β₁ * δ) := by
    funext M
    simp only [H]
    field_simp
    ring
  have hd1 : deriv (H δ β₁ β₂ γ₁ γ₂ α₁ α₂) = fun M : ℝ =>
      3 * γ₁ * M ^ 2 + 2 * (β₁ - α₂ + δ * γ₁ - γ₁) * M
        + (β₁ * δ - β₁ + α₂ - δ * γ₁ + α₁ * γ₂ / β₂) := by
    funext M
    rw [hpoly]
    exact (cubicDeriv _ _ _ _ M).deriv
  have hd2 : deriv (deriv (H δ β₁ β₂ γ₁ γ₂ α₁ α₂)) = fun M : ℝ =>
      6 * γ₁ * M + 2 * (β₁ - α₂ + δ * γ₁ - γ₁) := by
    funext M
    rw [hd1]
    have e := (quadDeriv (3 * γ₁) (2 * (β₁ - α₂ + δ * γ₁ - γ₁))
      (β₁ * δ - β₁ + α₂ - δ * γ₁ + α₁ * γ₂ / β₂) M).deriv
    rw [e]
    ring
  have h0z : H δ β₁ β₂ γ₁ γ₂ α₁ α₂ 0 = δ * (α₁ * γ₂ - β₁ * β₂) / β₂ := by
    simp only [hpoly]
    field_simp
    ring
  have hd1z : deriv (H δ β₁ β₂ γ₁ γ₂ α₁ α₂) 0
      = β₁ * δ - β₁ + α₂ - δ * γ₁ + α₁ * γ₂ / β₂ := by
    simp only [hd1]
    ring
  have hd2z : deriv (deriv (H δ β₁ β₂ γ₁ γ₂ α₁ α₂)) 0 = 2 * (β₁ - α₂ + δ * γ₁ - γ₁) := by
    simp only [hd2]
    ring
  have hsn : snBeta δ γ₁ α₂ 0 = γ₁ - α₂ / δ := by
    simp only [snBeta]
    field_simp
    ring
  have hc : α₁ = β₁ * β₂ / γ₂ → α₁ * γ₂ / β₂ = β₁ := by
    intro h
    rw [h]
    field_simp
  -- the origin is an equilibrium of the desingularised flow exactly on the locus
  have h1 : H δ β₁ β₂ γ₁ γ₂ α₁ α₂ 0 = 0 ↔ α₁ = β₁ * β₂ / γ₂ := by
    rw [h0z, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hδ0
        · field_simp
          linarith
      · exact absurd h hβ0
    · intro h
      left
      rw [h]
      field_simp
      ring
  refine ⟨h1, hsn, ⟨fun h => ⟨h1.1 h.1, ?_⟩, fun h => ⟨h1.2 h.1, ?_⟩⟩, fun ha hb => ?_⟩
  · obtain ⟨hA, hB⟩ := h
    rw [hd1z, hc (h1.1 hA)] at hB
    rw [hsn]
    field_simp
    linarith
  · obtain ⟨hA, hB⟩ := h
    rw [hsn] at hB
    rw [hd1z, hc hA, hB]
    field_simp
    ring
  · rw [hsn] at hb
    subst hb
    subst ha
    have hval2 : deriv (deriv (H δ (γ₁ - α₂ / δ) β₂ γ₁ γ₂ ((γ₁ - α₂ / δ) * β₂ / γ₂) α₂)) 0
        = 2 * (δ ^ 2 * γ₁ - α₂ * δ - α₂) / δ := by
      rw [hd2z]
      field_simp
      ring
    refine ⟨fun M => ?_, hval2, ?_⟩
    · simp only [hpoly]
      field_simp
      ring
    · rw [hval2]
      have key : 2 * (δ ^ 2 * γ₁ - α₂ * δ - α₂) / δ = 0 ↔ δ ^ 2 * γ₁ = α₂ * (1 + δ) := by
        rw [div_eq_zero_iff]
        constructor
        · rintro (h | h)
          · linear_combination h / 2
          · exact absurd h hδ0
        · intro h
          left
          linear_combination 2 * h
      exact not_congr key
