import OMAStatements.S_mo_486565
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_486565

open MeasureTheory

theorem aux_congr {G : Type} [MeasurableSpace G] (μ : Measure G) (a b : G → G) (hab : a = b)
    (ha : MeasurePreserving a μ μ) (hb : MeasurePreserving b μ μ) (f : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving a ha f = Lp.compMeasurePreserving b hb f := by
  subst hab; rfl

theorem aux_one {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (f : Lp ℂ 2 μ) : leftReg μ 1 f = f := by
  unfold leftReg
  rw [aux_congr μ _ id (by funext x; simp) _ (MeasurePreserving.id μ)]
  exact Lp.compMeasurePreserving_id_apply f

theorem aux_mul {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (g h : G) (f : Lp ℂ 2 μ) :
    leftReg μ (g * h) f = leftReg μ g (leftReg μ h f) := by
  unfold leftReg
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply aux_congr
  funext x; simp [mul_assoc]

theorem aux_inner {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) (f₁ f₂ : Lp ℂ 2 μ) :
    @inner ℂ (Lp ℂ 2 μ) _ (leftReg μ g f₁) (leftReg μ g f₂) =
        @inner ℂ (Lp ℂ 2 μ) _ f₁ f₂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x => g⁻¹ * x) (measurePreserving_mul_left μ g⁻¹)).inner_map_map
    f₁ f₂

theorem aux_all :
    ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
      (μ : Measure G) [μ.IsMulLeftInvariant],
      (∀ f : Lp ℂ 2 μ, leftReg μ 1 f = f) ∧
      (∀ (g h : G) (f : Lp ℂ 2 μ), leftReg μ (g * h) f = leftReg μ g (leftReg μ h f)) ∧
      (∀ (g : G) (c : ℂ) (f : Lp ℂ 2 μ), leftReg μ g (c • f) = c • leftReg μ g f) ∧
      (∀ (g : G) (f₁ f₂ : Lp ℂ 2 μ), leftReg μ g (f₁ + f₂) = leftReg μ g f₁ + leftReg μ g f₂) ∧
      (∀ (g : G) (f₁ f₂ : Lp ℂ 2 μ),
        @inner ℂ (Lp ℂ 2 μ) _ (leftReg μ g f₁) (leftReg μ g f₂) =
        @inner ℂ (Lp ℂ 2 μ) _ f₁ f₂) ∧
      (∀ g : G, Function.Bijective (leftReg μ g)) := by
  intro G _ _ _ μ _
  refine ⟨aux_one μ, aux_mul μ, ?_, ?_, aux_inner μ, ?_⟩
  · intro g c f
    exact (Lp.compMeasurePreservingₗ ℂ (fun x => g⁻¹ * x) (measurePreserving_mul_left μ g⁻¹)).map_smul c f
  · intro g f₁ f₂
    exact (Lp.compMeasurePreserving (E := ℂ) (p := 2) (fun x => g⁻¹ * x)
      (measurePreserving_mul_left μ g⁻¹)).map_add f₁ f₂
  · intro g
    refine Function.bijective_iff_has_inverse.mpr ⟨leftReg μ g⁻¹, ?_, ?_⟩
    · intro f; rw [← aux_mul, inv_mul_cancel, aux_one]
    · intro f; rw [← aux_mul, mul_inv_cancel, aux_one]

end OMA.S_mo_486565

theorem OMA.solution : type_of% @OMA.S_mo_486565.main := OMA.S_mo_486565.aux_all
