import OMAStatements.S_mo_406847_c2
import Mathlib

namespace P5_406847

open OMA.S_mo_406847_c2
open MeasureTheory Set

theorem branch (x l0 : ℂ) (Y : ℂ → ℂ) (hY : ContinuousAt Y l0) (h0 : Y l0 ≠ 0)
    (h : ∀ᶠ l in nhds l0, Y l ^ 2 = x * (x - 1) * (x - l)) :
    HasDerivAt (fun l => 1 / Y l) (1 / (2 * (x - l0) * Y l0)) l0 := by
  have e0 := h.self_of_nhds
  have hxl : x - l0 ≠ 0 := fun h' => h0 (by rw [h', mul_zero] at e0; exact pow_eq_zero_iff (two_ne_zero) |>.1 e0)
  have hxx : x * (x - 1) ≠ 0 := fun h' => h0 (by rw [h', zero_mul] at e0; exact pow_eq_zero_iff (two_ne_zero) |>.1 e0)
  have dY : HasDerivAt Y (-(x * (x - 1)) / (2 * Y l0)) l0 := by
    have g : HasDerivAt (fun z : ℂ => z ^ 2) (2 * Y l0) (Y l0) := by
      simpa using hasDerivAt_pow 2 (Y l0)
    have f : HasDerivAt (fun l : ℂ => Y l ^ 2) (-(x * (x - 1))) l0 := by
      have : HasDerivAt (fun l : ℂ => x * (x - 1) * (x - l)) (-(x * (x - 1))) l0 := by
        simpa using ((hasDerivAt_id l0).const_sub x).const_mul (x * (x - 1))
      exact this.congr_of_eventuallyEq h
    rw [hasDerivAt_iff_tendsto_slope] at f ⊢
    have hne : 2 * Y l0 ≠ 0 := mul_ne_zero two_ne_zero h0
    have s : Filter.Tendsto (fun l => Y l + Y l0) (nhdsWithin l0 {l0}ᶜ) (nhds (2 * Y l0)) := by
      have := (hY.add (continuousAt_const (y := Y l0))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {l0}ᶜ))
      rw [two_mul]; exact this
    refine (f.div s hne).congr' ?_
    filter_upwards [s.eventually_ne hne] with l hl
    simp only [Pi.div_apply, slope_def_field]
    field_simp
    ring
  have := dY.inv h0
  simp only [one_div]
  refine this.congr_deriv ?_
  have e1 : x * (x - 1) = Y l0 ^ 2 / (x - l0) := by rw [e0]; field_simp
  rw [e1]; field_simp

theorem final : ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    (∀ (x : ℂ) (Y : ℂ → ℂ), ContinuousAt Y l → Y l ≠ 0 →
      (∀ᶠ m in nhds l, Y m ^ 2 = x * (x - 1) * (x - m)) →
      HasDerivAt (fun m => 1 / Y m) (1 / (2 * (x - l) * Y l)) l ∧
      HasDerivAt (fun m => x / Y m) (x / (2 * (x - l) * Y l)) l) ∧
    (∀ c : Loop l,
      c.int (fun x y => 1 / (2 * (x - l) * y)) =
        (c.int (fun x y => x / y) - l * c.int (fun _ y => 1 / y)) / (2 * l * (l - 1)) ∧
      c.int (fun x y => x / (2 * (x - l) * y)) =
        (c.int (fun x y => x / y) - c.int (fun _ y => 1 / y)) / (2 * (l - 1))) := by
  intro l hl0 hl1
  have hl1' : l - 1 ≠ 0 := sub_ne_zero.2 hl1
  refine ⟨fun x Y c h0 h => ⟨branch x l Y c h0 h, ?_⟩, fun c => ?_⟩
  · have := (branch x l Y c h0 h).const_mul x
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun m => ?_)
    · ring
    · simp only; ring
  have mem : ∀ t ∈ Icc (0:ℝ) 1, c.x t - l ≠ 0 := fun t ht h => c.ne t ht (by
    have := c.on t; rw [h, mul_zero] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this)
  have Cx : ContinuousOn c.x (Icc 0 1) := fun t ht => (c.hx t ht).continuousAt.continuousWithinAt
  have Cy : ContinuousOn c.y (Icc 0 1) := fun t ht => (c.hy t ht).continuousAt.continuousWithinAt
  have u : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have I1 : IntervalIntegrable (fun t => 1 / c.y t * c.x' t) volume 0 1 :=
    ((continuousOn_const.div Cy c.ne).mul c.cx).intervalIntegrable_of_Icc zero_le_one
  have I2 : IntervalIntegrable (fun t => c.x t / c.y t * c.x' t) volume 0 1 :=
    ((Cx.div Cy c.ne).mul c.cx).intervalIntegrable_of_Icc zero_le_one
  have I3 : IntervalIntegrable (fun t => 1 / (2 * (c.x t - l) * c.y t) * c.x' t) volume 0 1 :=
    ((continuousOn_const.div ((continuousOn_const.mul (Cx.sub continuousOn_const)).mul Cy)
      fun t ht => mul_ne_zero (mul_ne_zero two_ne_zero (mem t ht)) (c.ne t ht)).mul c.cx).intervalIntegrable_of_Icc zero_le_one
  have Dg : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => c.y t / (c.x t - l))
      ((1/2) * (c.x t / c.y t * c.x' t) - (l/2) * (1 / c.y t * c.x' t)
        - l * (l - 1) * (1 / (2 * (c.x t - l) * c.y t) * c.x' t)) t := by
    intro t ht
    rw [u] at ht
    have hyn := c.ne t ht
    have hxn := mem t ht
    have d1 := (c.hy t ht).div ((c.hx t ht).sub_const l) hxn
    have d2 : 2 * c.y t * c.y' t = c.x' t * ((c.x t - 1) * (c.x t - l) + c.x t * (c.x t - l)
        + c.x t * (c.x t - 1)) := by
      have a := (c.hy t ht).pow 2
      have b := ((c.hx t ht).mul ((c.hx t ht).sub_const 1)).mul ((c.hx t ht).sub_const l)
      have e : (fun t => c.y t) ^ 2 = ((c.x * fun t => c.x t - 1) * fun t => c.x t - l) := by
        ext t; exact c.on t
      have e' : c.y ^ 2 = ((c.x * fun t => c.x t - 1) * fun t => c.x t - l) := e
      rw [e'] at a
      have := a.unique b
      simp only [Pi.mul_apply] at this
      push_cast at this
      linear_combination this
    refine d1.congr_deriv ?_
    have e := c.on t
    have : c.y' t = c.x' t * ((c.x t - 1) * (c.x t - l) + c.x t * (c.x t - l)
        + c.x t * (c.x t - 1)) / (2 * c.y t) := by
      rw [← d2]; field_simp
    rw [this]
    field_simp
    rw [e]
    ring
  have ex := intervalIntegral.integral_eq_sub_of_hasDerivAt Dg
    (((I2.const_mul _).sub (I1.const_mul _)).sub (I3.const_mul _))
  rw [c.closed.1, c.closed.2, sub_self, intervalIntegral.integral_sub ((I2.const_mul _).sub (I1.const_mul _)) (I3.const_mul _),
    intervalIntegral.integral_sub (I2.const_mul _) (I1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at ex
  have A : c.int (fun x y => 1 / (2 * (x - l) * y)) =
        (c.int (fun x y => x / y) - l * c.int (fun _ y => 1 / y)) / (2 * l * (l - 1)) := by
    simp only [Loop.int]
    rw [eq_div_iff (by simp [hl0, hl1'])]
    linear_combination (-2) * ex
  refine ⟨A, ?_⟩
  have B : c.int (fun x y => x / (2 * (x - l) * y)) =
      1 / 2 * c.int (fun _ y => 1 / y) + l * c.int (fun x y => 1 / (2 * (x - l) * y)) := by
    simp only [Loop.int]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (I1.const_mul _) (I3.const_mul _)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [u] at ht
    have hyn := c.ne t ht
    have hxn := mem t ht
    field_simp
    ring
  rw [B, A]
  field_simp
  ring

end P5_406847

theorem OMA.solution : type_of% @OMA.S_mo_406847_c2.main := P5_406847.final
