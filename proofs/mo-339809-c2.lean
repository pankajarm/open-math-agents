import OMAStatements.S_mo_339809_c2
import Mathlib

namespace MO339809C2

open OMA.S_mo_339809_c2

lemma dist_one_left {G : Type} [Group G] [MetricSpace G]
    (hinv : ∀ g x y : G, dist (g * x) (g * y) = dist x y) (x y : G) :
    dist (1 : G) (x⁻¹ * y) = dist x y := by
  rw [← hinv x⁻¹ x y, inv_mul_cancel]

lemma conv_support {G : Type} [Group G] (f₁ f₂ : G → ℂ) (h₁ : f₁.support.Finite)
    (h₂ : f₂.support.Finite) : (conv f₁ f₂).support.Finite := by
  refine (h₁.image2 (· * ·) h₂).subset ?_
  intro z hz
  by_contra hno
  apply hz
  have : ∀ y : G, f₁ y * f₂ (y⁻¹ * z) = 0 := by
    intro y
    by_contra hy
    apply hno
    refine ⟨y, left_ne_zero_of_mul hy, y⁻¹ * z, right_ne_zero_of_mul hy, ?_⟩
    simp
  simp only [conv, this, tsum_zero]

end MO339809C2

open OMA.S_mo_339809_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_339809_c2.main := by
  intro G _ _ hinv hball
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    refine ⟨fun g x y => ?_, ?_⟩
    · simp [convKernel, mul_inv_rev, mul_assoc]
    · obtain ⟨r, hr⟩ := (hf.image (fun s => dist (1 : G) s)).bddAbove
      refine ⟨r, fun x y hxy => ?_⟩
      by_contra h
      have : dist (1 : G) (x⁻¹ * y) ≤ r := hr ⟨x⁻¹ * y, h, rfl⟩
      rw [MO339809C2.dist_one_left hinv] at this
      linarith
  · intro K hK ⟨r, hr⟩
    refine ⟨fun y => K 1 y, ⟨?_, ?_⟩, ?_⟩
    · refine (hball r).subset ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_comm]
      by_contra h
      exact hy (hr 1 y (lt_of_not_ge h))
    · funext x y
      simp only [convKernel]
      rw [← hK x 1 (x⁻¹ * y)]
      simp
    · rintro f ⟨-, hf⟩
      funext y
      rw [← hf]
      simp [convKernel]
  · intro f₁ f₂ h₁ h₂
    refine ⟨MO339809C2.conv_support f₁ f₂ h₁ h₂, ?_⟩
    funext x z
    simp only [kMul, convKernel, conv]
    rw [← (Equiv.mulLeft x).tsum_eq]
    simp [mul_inv_rev, mul_assoc]
  · intro f
    funext x y
    simp [kAdj, convKernel, mul_inv_rev]
