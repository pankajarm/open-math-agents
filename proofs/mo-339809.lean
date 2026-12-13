import OMAStatements.S_mo_339809
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_339809

lemma kMul_ne_x214 {X : Type} (K₁ K₂ : X → X → ℂ) (x z : X) (h : kMul K₁ K₂ x z ≠ 0) :
    ∃ y, K₁ x y ≠ 0 ∧ K₂ y z ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  unfold kMul
  have : (fun y => K₁ x y * K₂ y z) = fun _ => 0 := by
    funext y
    by_cases hy : K₁ x y = 0
    · simp [hy]
    · simp [hc y hy]
  rw [this, tsum_zero]

theorem OMA.solution : type_of% @OMA.S_mo_339809.main := by
  intro X _ K₁ K₂ r₁ r₂ hp₁ hp₂ hs₁ hs₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    show K₁ x y + K₂ x y = 0
    rw [hp₁ x y (lt_of_le_of_lt (le_max_left _ _) h), hp₂ x y (lt_of_le_of_lt (le_max_right _ _) h),
      add_zero]
  · constructor
    · intro x
      refine ((hs₁.1 x).union (hs₂.1 x)).subset ?_
      intro y hy
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hy (by simp [hc.1, hc.2])
    · intro y
      refine ((hs₁.2 y).union (hs₂.2 y)).subset ?_
      intro x hx
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hx (by simp [hc.1, hc.2])
  · intro x z h
    by_contra hne
    obtain ⟨y, h1, h2⟩ := kMul_ne_x214 K₁ K₂ x z hne
    have d1 : dist x y ≤ r₁ := by
      by_contra hc; exact h1 (hp₁ x y (lt_of_not_ge hc))
    have d2 : dist y z ≤ r₂ := by
      by_contra hc; exact h2 (hp₂ y z (lt_of_not_ge hc))
    linarith [dist_triangle x y z]
  · constructor
    · intro x
      refine ((hs₁.1 x).biUnion (fun y _ => hs₂.1 y)).subset ?_
      intro z hz
      obtain ⟨y, h1, h2⟩ := kMul_ne_x214 K₁ K₂ x z hz
      exact Set.mem_biUnion (x := y) h1 h2
    · intro z
      refine ((hs₂.2 z).biUnion (fun y _ => hs₁.2 y)).subset ?_
      intro x hx
      obtain ⟨y, h1, h2⟩ := kMul_ne_x214 K₁ K₂ x z hx
      exact Set.mem_biUnion (x := y) h2 h1
  · intro x y h
    simp only [kAdj]
    rw [hp₁ y x (by rwa [dist_comm]), star_zero]
  · constructor
    · intro x
      refine (hs₁.2 x).subset ?_
      intro y hy
      simpa [kAdj] using hy
    · intro y
      refine (hs₁.1 y).subset ?_
      intro x hx
      simpa [kAdj] using hx
  · funext x z
    simp only [kAdj, kMul]
    rw [tsum_star]
    congr 1
    funext y
    rw [star_mul]
  · funext x y
    simp [kAdj]
