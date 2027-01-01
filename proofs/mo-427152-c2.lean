import OMAStatements.S_mo_427152_c2
import Mathlib

namespace W4cMo427152

open Filter Topology
open scoped ContDiff

/-- A continuous periodic function attains a global maximum. -/
theorem exists_max {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ} (hc : Continuous w)
    (hp : Function.Periodic w L) : ∃ x₀, ∀ x, w x ≤ w x₀ := by
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_isMaxOn
    (Set.nonempty_Icc.mpr hL.le) hc.continuousOn
  refine ⟨x₀, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ hL x
  rw [hxy]
  exact hx₀ (Set.Ico_subset_Icc_self hy)

/-- At a global maximum of a twice differentiable function, `w'' ≤ 0`. -/
theorem dd_nonpos {w : ℝ → ℝ} (hc : Continuous w) {x₀ : ℝ}
    (hmax : ∀ x, w x ≤ w x₀) : deriv (deriv w) x₀ ≤ 0 := by
  have hlmax : IsLocalMax w x₀ := Filter.Eventually.of_forall hmax
  have hd0 : deriv w x₀ = 0 := hlmax.deriv_eq_zero
  by_contra hpos
  push Not at hpos
  have hlmin : IsLocalMin w x₀ :=
    isLocalMin_of_deriv_deriv_pos hpos hd0 hc.continuousAt
  have heq : w =ᶠ[𝓝 x₀] fun _ => w x₀ := by
    filter_upwards [hlmin] with y hy
    exact le_antisymm (hmax y) hy
  have h1 : deriv w =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) := by
    filter_upwards [heq.deriv] with y hy
    rw [hy, deriv_const]
  have h2 := h1.deriv_eq
  rw [deriv_const] at h2
  linarith

/-- Half of the maximum principle: `w ≤ 0`. -/
theorem le_zero {L : ℝ} (hL : 0 < L) (B C w : ℝ → ℝ) (hC : ∀ x, C x < 0)
    (hw : ContDiff ℝ ∞ w) (hp : Function.Periodic w L)
    (he : ∀ x, deriv (deriv w) x + B x * deriv w x + C x * w x = 0) : ∀ x, w x ≤ 0 := by
  have hc : Continuous w := hw.continuous
  have hd : Differentiable ℝ w := hw.differentiable (by simp)
  obtain ⟨x₀, hx₀⟩ := exists_max hL hc hp
  have h1 := dd_nonpos hc hx₀
  have h0 : deriv w x₀ = 0 := (IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hx₀))
  have h2 := he x₀
  rw [h0, mul_zero, add_zero] at h2
  have h3 : C x₀ * w x₀ ≥ 0 := by linarith
  have h4 : w x₀ ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_neg_of_neg_of_pos (hC x₀) h
    linarith
  intro x
  exact (hx₀ x).trans h4

theorem deriv_periodic {L : ℝ} {v : ℝ → ℝ} (hp : Function.Periodic v L) :
    Function.Periodic (deriv v) L := by
  intro x
  rw [← deriv_comp_add_const]
  congr 1
  funext y
  exact hp y

end W4cMo427152

open scoped ContDiff in
open W4cMo427152 in
theorem OMA.solution : type_of% @OMA.S_mo_427152_c2.main := by
  intro L hL
  refine ⟨?_, ?_⟩
  · rintro B C w hC ⟨hw, hp⟩ he x
    have a := le_zero hL B C w hC hw hp he x
    have hneg : Function.Periodic (fun y => -w y) L := fun y => by simp [hp y]
    have he' : ∀ y, deriv (deriv fun y => -w y) y + B y * deriv (fun y => -w y) y
        + C y * (fun y => -w y) y = 0 := by
      intro y
      have hdn : deriv (fun y => -w y) = fun y => -deriv w y := by
        funext z; exact deriv.neg
      rw [hdn]
      have : deriv (fun y => -deriv w y) y = -deriv (deriv w) y := deriv.neg
      rw [this]
      have := he y
      linarith
    have b := le_zero hL B C (fun y => -w y) hC hw.neg hneg he' x
    linarith
  · rintro f v ⟨hv, hp⟩ hf
    have hd1 : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
    have hdd : Differentiable ℝ (deriv v) := hd1.differentiable (by simp)
    have hfc : Continuous f := by
      have : f = deriv (deriv v) := funext fun x => (hf x).symm
      rw [this]
      exact (contDiff_infty_iff_deriv.mp hd1).2.continuous
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := deriv v) (f' := f) (a := 0) (b := L)
      (fun x _ => by rw [← hf x]; exact (hdd x).hasDerivAt) (hfc.intervalIntegrable _ _)
    rw [hint]
    have := deriv_periodic hp 0
    rw [zero_add] at this
    rw [this, sub_self]
