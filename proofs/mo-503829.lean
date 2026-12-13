import OMAStatements.S_mo_503829
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213W2B

open Filter Topology

theorem coth_tendsto : Tendsto (fun x : ℝ => Real.cosh x / Real.sinh x) atTop (𝓝 1) := by
  have hu : Tendsto (fun x : ℝ => Real.exp (-x) * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim : Tendsto (fun x : ℝ => (1 + Real.exp (-x) * Real.exp (-x)) /
      (1 - Real.exp (-x) * Real.exp (-x))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add hu
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub hu
    have h3 := Tendsto.div this h2 (by norm_num)
    simp only [add_zero, sub_zero, div_one] at h3
    exact h3
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hab : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hb : Real.exp (-x) < 1 := by
    have := Real.exp_lt_exp.2 (show -x < 0 by linarith); simpa using this
  have hb0 : 0 < Real.exp (-x) := Real.exp_pos _
  have ha : 1 < Real.exp x := by
    have := Real.exp_lt_exp.2 hx; simpa using this
  have h1 : (1 - Real.exp (-x) * Real.exp (-x)) ≠ 0 := by nlinarith
  have h2 : (Real.exp x - Real.exp (-x)) ≠ 0 := by linarith
  rw [Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),
    div_eq_div_iff h1 h2]
  linear_combination (2 * Real.exp (-x)) * hab

theorem partA {M : Type*} [MetricSpace M] (γ : ℝ → M)
    (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |t - s|) :
    (∀ x : M, Filter.Tendsto (fun t : ℝ => dist x (γ t) - t) Filter.atTop
        (nhds (OMA.S_mo_503829.busemann γ x))) ∧
      (∀ x y : M, |OMA.S_mo_503829.busemann γ x - OMA.S_mo_503829.busemann γ y| ≤ dist x y) ∧
      (∀ x : M, Filter.Tendsto (fun t : ℝ => dist x (γ t)) Filter.atTop Filter.atTop) := by
  have hlow : ∀ x : M, ∀ t : ℝ, 0 ≤ t → t - dist x (γ 0) ≤ dist x (γ t) := by
    intro x t ht
    have h := hγ 0 t le_rfl ht
    rw [sub_zero, abs_of_nonneg ht] at h
    have := dist_triangle (γ 0) x (γ t)
    rw [dist_comm (γ 0) x] at this
    linarith
  have hanti : ∀ x : M, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      dist x (γ t) - t ≤ dist x (γ s) - s := by
    intro x s t hs hst
    have h := hγ s t hs (hs.trans hst)
    rw [abs_of_nonneg (by linarith)] at h
    have := dist_triangle x (γ s) (γ t)
    linarith
  have hbdd : ∀ x : M, BddBelow (Set.range fun t : Set.Ici (0 : ℝ) => dist x (γ t) - t) := by
    intro x
    refine ⟨-dist x (γ 0), ?_⟩
    rintro _ ⟨t, rfl⟩
    have := hlow x t t.2
    simp only
    linarith
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, show (0:ℝ) ≤ 0 from le_rfl⟩⟩
  have hle : ∀ x : M, ∀ t : ℝ, 0 ≤ t → OMA.S_mo_503829.busemann γ x ≤ dist x (γ t) - t :=
    fun x t ht => ciInf_le (hbdd x) (⟨t, ht⟩ : Set.Ici (0 : ℝ))
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨⟨t0, ht0⟩, hlt⟩ := exists_lt_of_ciInf_lt
      (show OMA.S_mo_503829.busemann γ x < OMA.S_mo_503829.busemann γ x + ε by linarith)
    refine ⟨t0, fun t ht => ?_⟩
    have h1 := hle x t (le_trans ht0 ht)
    have h2 := hanti x t0 t ht0 ht
    simp only at hlt
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have key : ∀ x y : M, OMA.S_mo_503829.busemann γ x ≤
        OMA.S_mo_503829.busemann γ y + dist x y := by
      intro x y
      have : OMA.S_mo_503829.busemann γ x - dist x y ≤ OMA.S_mo_503829.busemann γ y := by
        apply le_ciInf
        rintro ⟨t, ht⟩
        have h1 := hle x t ht
        have := dist_triangle x y (γ t)
        simp only
        linarith
      linarith
    intro x y
    rw [abs_le]
    have h1 := key x y
    have h2 := key y x
    rw [dist_comm] at h2
    constructor <;> linarith
  · intro x
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-dist x (γ 0))
      tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hlow x t ht
    simp only [id]
    linarith

theorem solution' : type_of% @OMA.S_mo_503829.main := by
  refine ⟨fun γ hγ => partA γ hγ, ?_⟩
  intro n K hK
  simp only
  have hc : 0 < Real.sqrt (-K) := Real.sqrt_pos.2 (by linarith)
  have hcr : ∀ {β : Type} {l : Filter β} (r : β → ℝ), Tendsto r l atTop →
      Tendsto (fun t => ((n - 1 : ℕ) : ℝ) * Real.sqrt (-K) *
        (Real.cosh (Real.sqrt (-K) * r t) / Real.sinh (Real.sqrt (-K) * r t))) l
        (𝓝 (((n - 1 : ℕ) : ℝ) * Real.sqrt (-K))) := by
    intro β l r hr
    have := coth_tendsto.comp (hr.const_mul_atTop hc)
    simpa using (tendsto_const_nhds (x := ((n - 1 : ℕ) : ℝ) * Real.sqrt (-K))).mul this
  refine ⟨hcr id tendsto_id, ?_, ?_⟩
  · exact tendsto_const_nhds.div_atTop tendsto_id
  · intro I r L C hI hr hle
    have := (hcr r hr).mul_const C
    exact le_of_tendsto_of_tendsto hI this hle

end OMA.X213W2B

theorem OMA.solution : type_of% @OMA.S_mo_503829.main := OMA.X213W2B.solution'
