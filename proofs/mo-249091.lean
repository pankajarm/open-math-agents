import OMAStatements.S_mo_249091
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_249091

theorem OMA.x202w5_part1 (G : Type) [Group G] (σ : MulAut G) (_hσ : ∀ g : G, σ (σ g) = g) :
    ∃ ι : (G ⧸ fixedSubgroup σ) → G,
      (∀ g : G, ι (QuotientGroup.mk g) = g * (σ g)⁻¹) ∧
      Function.Injective ι ∧
      (∀ h g : G, ι (QuotientGroup.mk (h * g)) = h * ι (QuotientGroup.mk g) * (σ h)⁻¹) := by
  refine ⟨Quotient.lift (fun g : G => g * (σ g)⁻¹) ?_, fun g => rfl, ?_, ?_⟩
  · intro a b hab
    have h1 : a⁻¹ * b ∈ fixedSubgroup σ := QuotientGroup.leftRel_apply.mp hab
    have h2 : σ (a⁻¹ * b) = a⁻¹ * b := h1
    rw [map_mul, map_inv] at h2
    show a * (σ a)⁻¹ = b * (σ b)⁻¹
    have : σ b = σ a * (a⁻¹ * b) := by
      have := congrArg (fun t => σ a * t) h2
      simpa [mul_assoc] using this
    rw [this]; group
  · intro x y hxy
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    have e : a * (σ a)⁻¹ = b * (σ b)⁻¹ := hxy
    rw [QuotientGroup.eq]
    show σ (a⁻¹ * b) = a⁻¹ * b
    rw [map_mul, map_inv]
    symm
    calc a⁻¹ * b = a⁻¹ * (b * (σ b)⁻¹) * σ b := by group
      _ = a⁻¹ * (a * (σ a)⁻¹) * σ b := by rw [e]
      _ = (σ a)⁻¹ * σ b := by group
  · intro h g
    show h * g * (σ (h * g))⁻¹ = h * (g * (σ g)⁻¹) * (σ h)⁻¹
    rw [map_mul]; group

theorem OMA.solution : type_of% @OMA.S_mo_249091.main := by
  refine ⟨OMA.x202w5_part1, ?_⟩
  intro G _ _ σ hl hr h
  refine Isometry.of_dist_eq fun x y => ?_
  rw [hr, hl]
