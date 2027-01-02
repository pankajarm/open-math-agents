import OMAStatements.S_mo_162046_c2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

open OMA.S_mo_162046_c2 Set MeasureTheory
open scoped Topology

private theorem second_pos {x : ℝ} (hx : 0 < x) :
    deriv (deriv φ) x = 4 / 9 * x ^ (-2 / 3 : ℝ) := by
  have h : φ =ᶠ[𝓝 x] (fun t : ℝ => t ^ (4 / 3 : ℝ)) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    simp [φ, abs_of_pos ht]
  rw [h.deriv.deriv_eq, Real.deriv_rpow_const', deriv_const_mul_field,
    Real.deriv_rpow_const, ← mul_assoc]
  norm_num

private theorem evenD (x : ℝ) : deriv (deriv φ) (-x) = deriv (deriv φ) x := by
  have hf : (fun t => φ (-t)) = φ := by funext t; simp [φ]
  have hg : (fun t => deriv φ (-t)) = (fun t => -deriv φ t) := by
    funext t
    have h := deriv_comp_neg φ t
    rw [hf] at h
    rw [h, neg_neg]
  have h := deriv_comp_neg (deriv φ) x
  rw [hg, deriv.fun_neg] at h
  exact (neg_inj.mp h).symm

private theorem threshold (R p : ℝ) (hR : 0 < R) :
    IntegrableOn (fun t => |deriv (deriv φ) t| ^ p) (Icc (-R) R) ↔ p < 3 / 2 := by
  let f := fun t => |deriv (deriv φ) t| ^ p
  have heq : EqOn f (fun t => (4 / 9 : ℝ) ^ p * t ^ ((-2 / 3 : ℝ) * p)) (Ioo 0 R) := by
    intro x hx
    have hx' := hx.1
    unfold f
    rw [second_pos hx', abs_of_pos (by positivity), Real.mul_rpow (by norm_num)
      (Real.rpow_nonneg hx'.le _), ← Real.rpow_mul hx'.le]
  have half : IntegrableOn f (Ioo 0 R) ↔ p < 3 / 2 := by
    rw [integrableOn_congr_fun heq measurableSet_Ioo, IntegrableOn,
      integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)),
      ← IntegrableOn, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact half.mp (h.mono_set (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩))
  · intro h
    have hi : IntervalIntegrable f volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr (half.mpr h)
    have hj : IntervalIntegrable (fun t => f (-t)) volume (-0) (-R) :=
      (IntervalIntegrable.iff_comp_neg).mp hi
    have even : (fun t => f (-t)) = f := by funext t; simp [f, evenD]
    rw [even, neg_zero] at hj
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp (hj.symm.trans hi)

theorem OMA.solution : type_of% @OMA.S_mo_162046_c2.main := by
  have dx : ∀ x y, ux x y = deriv φ x := fun x y => by
    unfold ux u
    exact deriv_sub_const _
  have dy : ∀ x y, uy x y = -deriv φ y := fun x y => by
    unfold uy u
    exact deriv_const_sub _
  constructor
  · intro x y
    change deriv (fun t => ux x t) y = 0 ∧ _
    simp only [dx, dy, deriv_const', and_self]
  intro R p hR _ μ
  have hμ : μ ≠ 0 := by
    unfold μ
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
    linarith
  let f : ℝ → ℝ := fun t => |deriv (deriv φ) t| ^ p
  constructor
  · simp_rw [dx]
    exact (Integrable.comp_fst_iff (f := f) hμ).trans (threshold R p hR)
  · have hy : ∀ x, uy x = fun t => -deriv φ t := fun x => funext (dy x)
    simp_rw [hy, deriv.fun_neg, abs_neg]
    exact (Integrable.comp_snd_iff (f := f) hμ).trans (threshold R p hR)
