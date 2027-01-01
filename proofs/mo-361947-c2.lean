import OMAStatements.S_mo_361947_c2
import Mathlib

open OMA.S_mo_361947_c2
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_361947_c2.main := by
  intro X c u μ hX hc hu hc0 hcne hupos heq
  by_contra hμ
  push Not at hμ
  obtain ⟨hud, hu'⟩ := contDiff_infty_iff_deriv.mp hu.1
  obtain ⟨hu'd, -⟩ := contDiff_infty_iff_deriv.mp hu'
  have hXc : Continuous X := hX.1.continuous
  -- a global maximum of `u`
  obtain ⟨x0, -, hx0⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one' ℝ)) hud.continuous.continuousOn
  have hmax : ∀ y, u y ≤ u x0 := by
    intro y
    have h1 := hu.2.sub_int_mul_eq (x := y) ⌊y⌋
    rw [mul_one] at h1
    rw [← h1]
    exact hx0 ⟨sub_nonneg.mpr (Int.floor_le y), by linarith [Int.lt_floor_add_one y]⟩
  have hd0 : deriv u x0 = 0 := by
    have : IsLocalMax u x0 := Filter.Eventually.of_forall hmax
    exact this.deriv_eq_zero
  -- integrating factor
  set F : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, X t with hF
  have hFd : ∀ x, HasDerivAt F (X x) x := fun x => (hXc.integral_hasStrictDerivAt 0 x).hasDerivAt
  set g : ℝ → ℝ := fun x => Real.exp (-F x) * deriv u x with hg
  have hgd : ∀ x, HasDerivAt g (Real.exp (-F x) * ((c x - μ) * u x)) x := by
    intro x
    have h1 : HasDerivAt (fun x => Real.exp (-F x)) (Real.exp (-F x) * (-X x)) x :=
      ((hFd x).neg).exp
    have h2 : HasDerivAt (deriv u) (deriv (deriv u) x) x := (hu'd x).hasDerivAt
    have h3 := h1.mul h2
    have e := heq x
    simp only [L] at e
    have e2 : Real.exp (-F x) * ((c x - μ) * u x) =
        Real.exp (-F x) * (-X x) * deriv u x + Real.exp (-F x) * deriv (deriv u) x := by
      linear_combination (Real.exp (-F x)) * e
    rw [e2]
    exact h3
  have hgmono : Monotone g := by
    apply monotone_of_deriv_nonneg (fun x => (hgd x).differentiableAt)
    intro x
    rw [(hgd x).deriv]
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by linarith [hc0 x]) (hupos x).le)
  have hderiv_nonneg : ∀ x, x0 ≤ x → 0 ≤ deriv u x := by
    intro x hx
    have h := hgmono hx
    simp only [hg, hd0, mul_zero] at h
    exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp h
  have hmono : MonotoneOn u (Set.Ici x0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x0) hud.continuous.continuousOn hud.differentiableOn
      (fun x hx => hderiv_nonneg x (by rw [interior_Ici] at hx; exact le_of_lt hx))
  have hright : ∀ x, x0 ≤ x → u x = u x0 := fun x hx =>
    le_antisymm (hmax x) (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)
  have hconst : ∀ y, u y = u x0 := by
    intro y
    have h1 := (hu.2.nat_mul ⌈x0 - y⌉₊) y
    rw [← h1]
    apply hright
    have := Nat.le_ceil (x0 - y)
    linarith
  have hufun : u = fun _ => u x0 := funext hconst
  obtain ⟨x1, hx1⟩ := hcne
  have e := heq x1
  rw [hufun] at e
  simp only [L, deriv_const', neg_zero, mul_zero, zero_add] at e
  have hpos := hupos x0
  have : c x1 = μ := mul_right_cancel₀ hpos.ne' e
  exact hx1 (le_antisymm (by linarith) (hc0 x1))
