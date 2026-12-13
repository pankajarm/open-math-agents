import OMAStatements.S_mo_32213
import Mathlib

-- Credit: @pankajarm

open MeasureTheory

namespace OMA.X199w1D

open OMA.S_mo_32213

theorem coe_mulL2 {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M)
    (f : Lp ℂ 2 μ) : (mulL2 g hg M hM hb f : X → ℂ) =ᵐ[μ] fun x => g x * f x :=
  MemLp.coeFn_toLp _

theorem norm_mulL2_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M)
    (f : Lp ℂ 2 μ) : ‖mulL2 g hg M hM hb f‖ ≤ M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coe_mulL2 g hg M hM hb f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

theorem mulL2_one {X : Type} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    mulL2 (μ := μ) (fun _ => 1) measurable_const 1 zero_le_one (fun _ => by simp) f = f := by
  apply Lp.ext
  filter_upwards [coe_mulL2 (μ := μ) (fun _ => (1 : ℂ)) measurable_const 1 zero_le_one
    (fun _ => by simp) f] with x hx
  rw [hx, one_mul]

theorem mulL2_add {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g₁ g₂ : X → ℂ) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ x, ‖g₁ x‖ ≤ M₁) (hb₂ : ∀ x, ‖g₂ x‖ ≤ M₂) (f : Lp ℂ 2 μ) :
    mulL2 (fun x => g₁ x + g₂ x) (hg₁.add hg₂) (M₁ + M₂) (add_nonneg hM₁ hM₂)
          (fun x => (norm_add_le _ _).trans (add_le_add (hb₁ x) (hb₂ x))) f =
      mulL2 g₁ hg₁ M₁ hM₁ hb₁ f + mulL2 g₂ hg₂ M₂ hM₂ hb₂ f := by
  apply Lp.ext
  filter_upwards [coe_mulL2 (fun x => g₁ x + g₂ x) (hg₁.add hg₂) (M₁ + M₂) (add_nonneg hM₁ hM₂)
          (fun x => (norm_add_le _ _).trans (add_le_add (hb₁ x) (hb₂ x))) f,
    coe_mulL2 g₁ hg₁ M₁ hM₁ hb₁ f, coe_mulL2 g₂ hg₂ M₂ hM₂ hb₂ f,
    Lp.coeFn_add (mulL2 g₁ hg₁ M₁ hM₁ hb₁ f) (mulL2 g₂ hg₂ M₂ hM₂ hb₂ f)] with x h h1 h2 h3
  rw [h, h3, Pi.add_apply, h1, h2]
  ring

theorem inner_mulL2 {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M)
    (f₁ f₂ : Lp ℂ 2 μ) :
    @inner ℂ _ _ (mulL2 g hg M hM hb f₁) f₂ =
      @inner ℂ _ _ f₁ (mulL2 (fun x => starRingEnd ℂ (g x))
        (Complex.continuous_conj.measurable.comp hg) M hM (fun x => by simpa using hb x) f₂) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_mulL2 g hg M hM hb f₁, coe_mulL2 (fun x => starRingEnd ℂ (g x))
        (Complex.continuous_conj.measurable.comp hg) M hM (fun x => by simpa using hb x) f₂]
    with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul]
  ring

end OMA.X199w1D

open OMA.S_mo_32213 in
theorem OMA.solution : type_of% @OMA.S_mo_32213.main := by
  intro X _ μ H _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg M hM hb f
    show ‖(toeplitz H g hg M hM hb f : Lp ℂ 2 μ)‖ ≤ M * ‖(f : Lp ℂ 2 μ)‖
    exact (H.norm_starProjection_apply_le _).trans (OMA.X199w1D.norm_mulL2_le g hg M hM hb f.1)
  · intro f
    apply Subtype.ext
    show H.starProjection (mulL2 _ _ _ _ _ f.1) = f.1
    rw [OMA.X199w1D.mulL2_one]
    exact Submodule.starProjection_eq_self_iff.mpr f.2
  · intro g₁ g₂ hg₁ hg₂ M₁ M₂ hM₁ hM₂ hb₁ hb₂ f
    apply Subtype.ext
    show H.starProjection (mulL2 _ _ _ _ _ f.1) =
      H.starProjection (mulL2 _ _ _ _ _ f.1) + H.starProjection (mulL2 _ _ _ _ _ f.1)
    rw [OMA.X199w1D.mulL2_add, map_add]
  · intro g hg M hM hb f₁ f₂
    rw [Submodule.coe_inner, Submodule.coe_inner]
    show @inner ℂ _ _ (H.starProjection (mulL2 g hg M hM hb f₁.1)) f₂.1 =
      @inner ℂ _ _ f₁.1 (H.starProjection (mulL2 _ _ M hM _ f₂.1))
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr f₂.2,
      ← Submodule.inner_starProjection_left_eq_right H f₁.1,
      Submodule.starProjection_eq_self_iff.mpr f₁.2]
    exact OMA.X199w1D.inner_mulL2 g hg M hM hb f₁.1 f₂.1
