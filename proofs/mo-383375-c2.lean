import OMAStatements.S_mo_383375_c2
import Mathlib

namespace W383375

open OMA.S_mo_383375_c2 Filter Topology

theorem postFn_eq : postFn = expNegInvGlue := by
  funext x
  unfold postFn expNegInvGlue
  split_ifs <;> simp [neg_div, one_div]

theorem postFn_pos {x : ℝ} (hx : 0 < x) : 0 < postFn x := by
  rw [postFn_eq]; exact expNegInvGlue.pos_of_pos hx

theorem postFn_zero {x : ℝ} (hx : x ≤ 0) : postFn x = 0 := by
  rw [postFn_eq]; exact expNegInvGlue.zero_of_nonpos hx

theorem identity (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f g : E → F) (U : Set E) (hf : AnalyticOnNhd ℝ f Set.univ)
    (hg : AnalyticOnNhd ℝ g Set.univ) (hU : IsOpen U) (hne : U.Nonempty)
    (hfg : Set.EqOn f g U) : f = g := by
  obtain ⟨z, hz⟩ := hne
  have hev : f =ᶠ[𝓝 z] g := Filter.mem_of_superset (hU.mem_nhds hz) hfg
  exact AnalyticOnNhd.eq_of_eventuallyEq hf hg hev

/-- A function analytic at `a`, vanishing at points arbitrarily close to `a` and nonzero at
points arbitrarily close to `a`, cannot exist. -/
theorem not_analytic_of {h : ℝ → ℝ} {a : ℝ}
    (hz : ∀ ε > 0, ∃ x, x ≠ a ∧ |x - a| < ε ∧ h x = 0)
    (hp : ∀ ε > 0, ∃ x, |x - a| < ε ∧ h x ≠ 0) : ¬ AnalyticAt ℝ h a := by
  intro ha
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
  · obtain ⟨ε, εpos, hε⟩ := Metric.eventually_nhds_iff.1 h0
    obtain ⟨x, hx, hx0⟩ := hp ε εpos
    exact hx0 (hε (by rw [Real.dist_eq]; exact hx))
  · rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨ε, εpos, hε⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨x, hxa, hx, hx0⟩ := hz ε εpos
    exact hε (by rw [Real.dist_eq]; exact hx) hxa hx0

theorem bump_pos_iff (x : ℝ) : 0 < bump x ↔ 0 < x ∧ x < 1 := by
  unfold bump
  constructor
  · intro h
    by_contra hc
    rcases not_and_or.1 hc with h1 | h1
    · rw [postFn_zero (not_lt.1 h1)] at h; simp at h
    · rw [postFn_zero (by linarith [not_lt.1 h1] : 1 - x ≤ 0)] at h; simp at h
  · rintro ⟨h0, h1⟩
    exact mul_pos (postFn_pos h0) (postFn_pos (by linarith))

theorem bump_zero_iff (x : ℝ) : bump x = 0 ↔ x ≤ 0 ∨ 1 ≤ x := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have := (bump_pos_iff x).2 ⟨hc.1, hc.2⟩
    linarith
  · rintro (h | h)
    · unfold bump; rw [postFn_zero h]; simp
    · unfold bump; rw [postFn_zero (by linarith : 1 - x ≤ 0)]; simp

theorem bump_not0 : ¬ AnalyticAt ℝ bump 0 := by
  apply not_analytic_of
  · intro ε hε
    refine ⟨-(ε / 2), by linarith, ?_, (bump_zero_iff _).2 (Or.inl (by linarith))⟩
    rw [sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
  · intro ε hε
    refine ⟨min (ε / 2) (1 / 2), ?_, ?_⟩
    · rw [sub_zero, abs_of_pos (lt_min (by linarith) (by norm_num))]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · apply ne_of_gt
      rw [bump_pos_iff]
      exact ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩

theorem bump_not1 : ¬ AnalyticAt ℝ bump 1 := by
  apply not_analytic_of
  · intro ε hε
    refine ⟨1 + ε / 2, by linarith, ?_, (bump_zero_iff _).2 (Or.inr (by linarith))⟩
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  · intro ε hε
    refine ⟨1 - min (ε / 2) (1 / 2), ?_, ?_⟩
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (lt_min (by linarith) (by norm_num))]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · apply ne_of_gt
      rw [bump_pos_iff]
      have h1 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have h2 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      constructor <;> linarith

theorem postFn_not0 : ¬ AnalyticAt ℝ postFn 0 := by
  apply not_analytic_of
  · intro ε hε
    refine ⟨-(ε / 2), by linarith, ?_, postFn_zero (by linarith)⟩
    rw [sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
  · intro ε hε
    refine ⟨ε / 2, ?_, (postFn_pos (by linarith)).ne'⟩
    rw [sub_zero, abs_of_pos (by linarith)]; linarith

theorem postFn_smooth (n : ℕ) : ContDiff ℝ n postFn := by
  rw [postFn_eq]; exact expNegInvGlue.contDiff

theorem bump_smooth (n : ℕ) : ContDiff ℝ n bump := by
  have h1 := postFn_smooth n
  have h2 : ContDiff ℝ n (fun x : ℝ => postFn (1 - x)) :=
    h1.comp (contDiff_const.sub contDiff_id)
  exact h1.mul h2

theorem compact_support (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (hR : ∃ R : ℝ, ∀ x, R < |x| → f x = 0) : f = 0 := by
  obtain ⟨R, hR⟩ := hR
  apply identity ℝ ℝ f 0 (Set.Ioi (|R|)) hf (fun x _ => analyticAt_const) isOpen_Ioi
    ⟨|R| + 1, by simp⟩
  intro x hx
  have hx' : |R| < x := hx
  have : R < |x| := by
    rw [abs_of_pos (lt_of_le_of_lt (abs_nonneg R) hx')]
    exact lt_of_le_of_lt (le_abs_self R) hx'
  simpa using hR x this

end W383375

theorem OMA.solution : type_of% @OMA.S_mo_383375_c2.main := by
  refine ⟨?_, W383375.compact_support, W383375.postFn_smooth, W383375.postFn_not0,
    W383375.bump_smooth, W383375.bump_pos_iff, W383375.bump_zero_iff, W383375.bump_not0,
    W383375.bump_not1⟩
  intro E F _ _ _ _ f g U hf hg hU hne hfg
  exact W383375.identity E F f g U hf hg hU hne hfg
