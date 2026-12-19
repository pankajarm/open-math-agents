import OMAStatements.S_mo_163495
import Mathlib
-- Credit: @pankajarm

open Filter
open scoped Topology

namespace OMA.X244w2_163

theorem exp_deriv (α s : ℝ) :
    HasDerivAt (fun s => Real.exp (-α * s)) (-α * Real.exp (-α * s)) s := by
  have := ((hasDerivAt_id' s).const_mul (-α)).exp
  convert this using 1
  ring

theorem exp_gap (α t : ℝ) (hα : 0 ≤ α) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.exp (-α) * (α * t) ≤ Real.exp (-α * (1 - t) ^ 2) - Real.exp (-α) := by
  have h1 : -α * (1 - t) ^ 2 = -α + α * t * (2 - t) := by ring
  rw [h1, Real.exp_add]
  have h2 := Real.add_one_le_exp (α * t * (2 - t))
  have h3 : α * t ≤ α * t * (2 - t) := by
    have : 0 ≤ α * t := mul_nonneg hα ht0.le
    nlinarith
  have h4 := Real.exp_pos (-α)
  nlinarith

theorem solve :
    ∀ (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
      (u c : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ),
    ‖a‖ = 1 → u a = 0 →
    ContinuousOn u {x | ‖x‖ ≤ 1} → ContinuousOn c {x | ‖x‖ ≤ 1} →
    (∀ x, ‖x‖ ≤ 1 → 0 ≤ u x) → (∀ x, ‖x‖ < 1 → 0 < u x) →
    (∀ x, ‖x‖ < 1 → ∀ f g h : ℝ → ℝ,
      (∀ s, HasDerivAt f (g s) s) → (∀ s, HasDerivAt g (h s) s) →
      Continuous h →
      (∀ y, ‖y‖ ≤ 1 → f (‖y‖^2) ≤ u y) → f (‖x‖^2) = u x →
      4 * ‖x‖^2 * h (‖x‖^2) + 2 * (n : ℝ) * g (‖x‖^2) ≤ -c x * u x) →
    Tendsto (fun t : ℝ => (u ((1-t) • a) - u a) / t) (𝓝[>] 0) (𝓝 d) →
    0 < d := by
  intro n a u c d ha hua hu hc hu0 hupos htest hlim
  set B : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ ≤ 1} with hBdef
  have hB : IsCompact B := by
    have : B = Metric.closedBall 0 1 := by ext; simp [hBdef]
    rw [this]; exact isCompact_closedBall 0 1
  set B2 : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ ≤ 1 / 2} with hB2def
  have hB2 : IsCompact B2 := by
    have : B2 = Metric.closedBall 0 (1 / 2) := by ext; simp [hB2def]
    rw [this]; exact isCompact_closedBall 0 (1 / 2)
  have hB2B : B2 ⊆ B := by
    intro y hy
    simp only [hB2def, hBdef, Set.mem_ofPred_eq] at hy ⊢
    linarith
  -- bound on c
  obtain ⟨C0, hC0⟩ := hB.exists_bound_of_continuousOn hc
  set C := max C0 0 with hCdef
  have hCnn : 0 ≤ C := le_max_right _ _
  have hCb : ∀ x ∈ B, |c x| ≤ C := by
    intro x hx
    have := hC0 x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  -- minimum of u on the half ball
  obtain ⟨y0, hy0, hy0min⟩ := hB2.exists_isMinOn ⟨0, by simp [hB2def]⟩ (hu.mono hB2B)
  have hm : 0 < u y0 := by
    apply hupos
    have : ‖y0‖ ≤ 1 / 2 := hy0
    linarith
  set ε := u y0 / 2 with hεdef
  have hε : 0 < ε := by positivity
  set α : ℝ := 2 * n + C + 1 with hαdef
  have hα1 : 1 ≤ α := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hα0 : 0 ≤ α := by linarith
  -- comparison
  set w : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => ε * (Real.exp (-α * ‖y‖ ^ 2) - Real.exp (-α)) - u y with hwdef
  have hwc : ContinuousOn w B := by
    have : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        ε * (Real.exp (-α * ‖y‖ ^ 2) - Real.exp (-α))) := by fun_prop
    exact this.continuousOn.sub hu
  obtain ⟨x0, hx0, hx0max⟩ := hB.exists_isMaxOn ⟨0, by simp [hBdef]⟩ hwc
  have hcomp : ∀ y ∈ B, ε * (Real.exp (-α * ‖y‖ ^ 2) - Real.exp (-α)) ≤ u y := by
    have hM : w x0 ≤ 0 := by
      by_contra hMpos
      push Not at hMpos
      have hx0n : ‖x0‖ ≤ 1 := hx0
      rcases eq_or_lt_of_le hx0n with h1 | h1
      · have : w x0 = - u x0 := by
          simp only [hwdef, h1]; ring_nf
        have := hu0 x0 hx0n
        linarith
      rcases le_or_gt ‖x0‖ (1 / 2) with h2 | h2
      · have hle : u y0 ≤ u x0 := hy0min (show x0 ∈ B2 from h2)
        have hexp : Real.exp (-α * ‖x0‖ ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ α * ‖x0‖ ^ 2 := by positivity
          linarith
        have hexp2 := Real.exp_pos (-α)
        have : w x0 ≤ ε - u x0 := by
          simp only [hwdef]
          nlinarith
        linarith
      · -- interior touching point
        set M := w x0 with hMdef
        have hd2 : ∀ s, HasDerivAt (fun s => ε * (-α * Real.exp (-α * s)))
            (ε * (-α * (-α * Real.exp (-α * s)))) s := by
          intro s
          exact ((exp_deriv α s).const_mul (-α)).const_mul ε
        have hd1 : ∀ s, HasDerivAt (fun s => ε * (Real.exp (-α * s) - Real.exp (-α)) - M)
            (ε * (-α * Real.exp (-α * s))) s := by
          intro s
          exact (((exp_deriv α s).sub_const (Real.exp (-α))).const_mul ε).sub_const M
        have hcont : Continuous (fun s => ε * (-α * (-α * Real.exp (-α * s)))) := by fun_prop
        have key := htest x0 h1 _ _ _ hd1 hd2 hcont
          (by
            intro y hy
            have := hx0max (show y ∈ B from hy)
            simp only [Set.mem_ofPred_eq, hwdef] at this
            linarith)
          (by simp only [hMdef, hwdef]; ring)
        beta_reduce at key
        set S := ‖x0‖ ^ 2 with hSdef
        set E := Real.exp (-α * S) with hEdef
        have hS : 1 / 4 ≤ S := by
          rw [hSdef]; nlinarith
        have hE : 0 < E := Real.exp_pos _
        have hP : 0 < ε * E := mul_pos hε hE
        have hux : u x0 = ε * (E - Real.exp (-α)) - M := by
          simp only [hMdef, hwdef, hEdef, hSdef]; ring
        have hux0 : 0 ≤ u x0 := hu0 x0 hx0n
        have huxE : u x0 ≤ ε * E := by
          have := Real.exp_pos (-α)
          rw [hux]; nlinarith
        have hcx : -c x0 * u x0 ≤ C * u x0 := by
          have h3 := hCb x0 hx0
          have h4 : -c x0 ≤ C := by
            have := neg_abs_le (c x0)
            linarith
          exact mul_le_mul_of_nonneg_right h4 hux0
        have hCu : C * u x0 ≤ C * (ε * E) := mul_le_mul_of_nonneg_left huxE hCnn
        have hL1 : 4 * S * (ε * (-α * (-α * E))) + 2 * (n : ℝ) * (ε * (-α * E))
            = (ε * E) * (4 * S * α ^ 2 - 2 * n * α) := by ring
        have hQ : C + 1 ≤ 4 * S * α ^ 2 - 2 * n * α := by
          have h5 : α ^ 2 ≤ 4 * S * α ^ 2 := by nlinarith [sq_nonneg α]
          have h6 : α ^ 2 - 2 * n * α = α * (C + 1) := by rw [hαdef]; ring
          have h7 : C + 1 ≤ α * (C + 1) := by nlinarith
          linarith
        have hL2 : (ε * E) * (C + 1) ≤ (ε * E) * (4 * S * α ^ 2 - 2 * n * α) :=
          mul_le_mul_of_nonneg_left hQ hP.le
        linarith
    intro y hy
    have := hx0max hy
    simp only [Set.mem_ofPred_eq, hwdef] at this
    linarith
  -- lower bound for the difference quotient
  set κ := ε * (Real.exp (-α) * α) with hκdef
  have hκ : 0 < κ := by
    have := Real.exp_pos (-α)
    positivity
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), κ ≤ (u ((1 - t) • a) - u a) / t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hnorm : ‖(1 - t) • a‖ = 1 - t := by
      rw [norm_smul, ha, Real.norm_eq_abs, abs_of_pos (by linarith)]; ring
    have hmem : (1 - t) • a ∈ B := by
      show ‖(1 - t) • a‖ ≤ 1
      rw [hnorm]; linarith
    have h1 := hcomp _ hmem
    rw [hnorm] at h1
    have h2 := exp_gap α t hα0 ht0 ht1.le
    rw [hua, sub_zero, le_div_iff₀ ht0]
    have h3 : κ * t = ε * (Real.exp (-α) * (α * t)) := by rw [hκdef]; ring
    rw [h3]
    have := mul_le_mul_of_nonneg_left h2 hε.le
    linarith
  exact lt_of_lt_of_le hκ (ge_of_tendsto hlim hev)

end OMA.X244w2_163

theorem OMA.solution : type_of% @OMA.S_mo_163495.main := OMA.X244w2_163.solve
