import OMAStatements.S_arxiv_2311_14201_c2
import Mathlib

open OMA.S_arxiv_2311_14201_c2

namespace WG01E

theorem heun_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (h₁ h₂ : ℝ) (y : Fin n → ℝ) :
    heun A B h₁ h₂ y = y + (h₁ • A + h₂ • B).mulVec y +
      (1 / 2 : ℝ) • ((h₁ • A + h₂ • B) * (h₁ • A + h₂ • B)).mulVec y := by
  unfold heun euler incr
  rw [Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  module

theorem euler_sum {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (h₁ h₂ L : ℝ) (y : Fin n → ℝ) :
    (euler A B h₁ h₂ y - taylor2 A B h₁ h₂ L y) + (euler A B h₁ h₂ y - taylor2 A B h₁ h₂ (-L) y)
      = -((h₁ • A + h₂ • B) * (h₁ • A + h₂ • B)).mulVec y := by
  unfold euler incr taylor2
  rw [neg_smul]
  module

end WG01E

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_14201_c2.main := by
  refine ⟨fun n A B h₁ h₂ L y => ⟨?_, ?_, WG01E.euler_sum A B h₁ h₂ L y⟩, ?_⟩
  · rw [WG01E.heun_eq]
    unfold taylor2
    module
  · rw [WG01E.heun_eq]
    unfold taylor2
    rw [neg_smul]
    module
  · intro L h
    rw [WG01E.euler_sum] at h
    have h0 := congrFun h 0
    simp [Matrix.mulVec, dotProduct] at h0
