import OMAStatements.S_mo_388985
import Mathlib

namespace OMA.W3001b

open OMA.S_mo_388985

theorem aux :
    ∀ (U : Set Spacetime), IsOpen U →
    ∀ (star : Spacetime → (Fiber 2 ≃ₗ[ℝ] Fiber 2)),
      (∀ x ∈ U, ∀ b : Fiber 2, star x (star x b) = -b) →
    ∀ (A V : Form 1), ContDiffOn ℝ 2 A U → ContDiffOn ℝ 2 V U →
    ∀ (F : Form 2) (Kₑ Kₘ : Form 3),
      Set.EqOn F (extDerivWithin A U) U →
      Set.EqOn F (fun x ↦ star x (extDerivWithin V U x)) U →
      Set.EqOn (extDerivWithin F U) Kₘ U →
      Set.EqOn (extDerivWithin (fun x ↦ star x (F x)) U) Kₑ U →
      Set.EqOn Kₑ 0 U ∧ Set.EqOn Kₘ 0 U := by
  intro U hU star hstar A V hA hV F Ke Km hFA hFV hKm hKe
  have hUD : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hcl : ∀ x ∈ U, x ∈ closure (interior U) := by
    intro x hx
    rw [hU.interior_eq]
    exact subset_closure hx
  have hr : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞) := by simp
  constructor
  · intro x hx
    have h1 : Set.EqOn (fun y ↦ star y (F y)) ((-1 : ℝ) • extDerivWithin V U) U := by
      intro y hy
      simp only [Pi.smul_apply, neg_one_smul]
      rw [hFV hy]
      exact hstar y hy _
    rw [← hKe hx, extDerivWithin_congr' h1 hx,
      extDerivWithin_smul _ _ (hUD.uniqueDiffWithinAt hx),
      extDerivWithin_extDerivWithin_apply (hV.contDiffWithinAt hx) hr hUD (hcl x hx) hx,
      smul_zero]
    rfl
  · intro x hx
    rw [← hKm hx, extDerivWithin_congr' hFA hx,
      extDerivWithin_extDerivWithin_apply (hA.contDiffWithinAt hx) hr hUD (hcl x hx) hx]
    rfl

end OMA.W3001b

theorem OMA.solution : type_of% @OMA.S_mo_388985.main := OMA.W3001b.aux

