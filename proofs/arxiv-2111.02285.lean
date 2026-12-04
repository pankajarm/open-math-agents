import OMAStatements.S_arxiv_2111_02285
import Mathlib

theorem OMA.W265.bnd1 (l R : ℝ) (s : ℂ) (hR : 0 < R) (hl : 2 * R ≤ l) (hs : ‖s‖ < R) :
    ‖(l : ℂ) / (s + l)‖ ≤ 2 := by
  have hl0 : 0 < l := by linarith
  have h1 : l - ‖s‖ ≤ ‖s + (l : ℂ)‖ := by
    have := norm_sub_norm_le (l : ℂ) (-s)
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hl0.le, sub_neg_eq_add, add_comm] at this
    exact this
  have h2 : 0 < ‖s + (l : ℂ)‖ := by linarith
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl0.le, div_le_iff₀ h2]
  linarith

theorem OMA.W265.bnd2 (l : ℝ) (s : ℂ) (hl : 0 < l) (hs : 0 < s.re) :
    ‖(l : ℂ) / (s + l)‖ ≤ 1 := by
  have h1 : s.re + l ≤ ‖s + (l : ℂ)‖ := by
    have := Complex.abs_re_le_norm (s + (l : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re] at this
    exact le_trans (le_abs_self _) this
  have h2 : 0 < ‖s + (l : ℂ)‖ := by linarith
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, div_le_iff₀ h2]
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_02285.main := by
  intro I _ eigenvalue a left right hpos htend hlr hsum hsumk
  -- the uniform tail estimate on a ball
  have tail : ∀ (k : I) (R : ℝ), 0 < R → ∃ N0 : ℕ, ∀ n, N0 ≤ n → ∀ s : ℂ, ‖s‖ < R →
      ‖OMA.S_arxiv_2111_02285.spectralTerm eigenvalue a k n s‖ ≤ 2 * ‖a k n‖ := by
    intro k R hR
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (htend.eventually (Filter.eventually_ge_atTop (2 * R)))
    refine ⟨N0, fun n hn s hs => ?_⟩
    unfold OMA.S_arxiv_2111_02285.spectralTerm
    rw [norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right (OMA.W265.bnd1 _ R s hR (hN0 n hn) hs) (norm_nonneg _)
  have summ : ∀ (k : I) (s : ℂ),
      Summable (fun n => OMA.S_arxiv_2111_02285.spectralTerm eigenvalue a k n s) := by
    intro k s
    obtain ⟨N0, hN0⟩ := tail k (‖s‖ + 1) (by positivity)
    refine (summable_nat_add_iff N0).1 ?_
    refine Summable.of_norm_bounded (g := fun m => 2 * ‖a k (m + N0)‖)
      (((summable_nat_add_iff N0).2 (hsum k)).mul_left 2) (fun m => ?_)
    exact hN0 (m + N0) (Nat.le_add_left _ _) s (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro k R hR
    obtain ⟨N0, hN0⟩ := tail k R hR
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := tendsto_sum_nat_add (fun n => ‖a k n‖)
    have hev := (tendsto_order.1 ht).2 (ε / 3) (by positivity)
    filter_upwards [hev, Filter.eventually_ge_atTop N0] with N hN hNN
    intro s hs
    have hs' : ‖s‖ < R := by
      have := hs.1
      rwa [Metric.mem_ball, dist_zero_right] at this
    rw [dist_eq_norm, ← (summ k s).sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hsN : Summable (fun m => ‖a k (m + N)‖) := (summable_nat_add_iff N).2 (hsum k)
    have := tsum_of_norm_bounded (hsN.hasSum.mul_left 2)
      (f := fun m => OMA.S_arxiv_2111_02285.spectralTerm eigenvalue a k (m + N) s)
      (fun m => hN0 (m + N) (by omega) s hs')
    have h0 : 0 ≤ ∑' m, ‖a k (m + N)‖ := tsum_nonneg fun _ => norm_nonneg _
    linarith
  · intro k s0 hs0
    apply DifferentiableAt.differentiableWithinAt
    set R := ‖s0‖ + 1 with hRdef
    have hR : 0 < R := by positivity
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1
      (htend.eventually (Filter.eventually_ge_atTop (2 * R)))
    have hpart : ∀ n, DifferentiableAt ℂ
        (fun s => OMA.S_arxiv_2111_02285.spectralTerm eigenvalue a k n s) s0 := by
      intro n
      have hne : s0 + (eigenvalue n : ℂ) ≠ 0 := by
        intro h
        apply hs0
        exact ⟨n, by linear_combination -h⟩
      unfold OMA.S_arxiv_2111_02285.spectralTerm
      exact (differentiableAt_const _).mul
        ((differentiableAt_const _).div (differentiableAt_id.add_const _) hne)
    have htailD : DifferentiableOn ℂ
        (fun s => ∑' m, OMA.S_arxiv_2111_02285.spectralTerm eigenvalue a k (m + N0) s)
        (Metric.ball 0 R) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (((summable_nat_add_iff N0).2 (hsum k)).mul_left 2) (fun m => ?_) Metric.isOpen_ball
        (fun m s hs => ?_)
      · intro s hs
        apply DifferentiableAt.differentiableWithinAt
        have hl := hN0 (m + N0) (Nat.le_add_left _ _)
        have hs' : ‖s‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hs
        have hne : s + (eigenvalue (m + N0) : ℂ) ≠ 0 := by
          intro h
          have : s = -(eigenvalue (m + N0) : ℂ) := by linear_combination h
          rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hs'
          linarith
        unfold OMA.S_arxiv_2111_02285.spectralTerm
        exact (differentiableAt_const _).mul
          ((differentiableAt_const _).div (differentiableAt_id.add_const _) hne)
      · have hs' : ‖s‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hs
        unfold OMA.S_arxiv_2111_02285.spectralTerm
        rw [norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (OMA.W265.bnd1 _ R s hR (hN0 (m + N0) (Nat.le_add_left _ _)) hs') (norm_nonneg _)
    have hball : Metric.ball (0 : ℂ) R ∈ nhds s0 :=
      Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hD := (DifferentiableAt.sum (u := Finset.range N0) (fun n _ => hpart n)).add
      (htailD.differentiableAt hball)
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards with s
    rw [← (summ k s).sum_add_tsum_nat_add N0]
    simp [Finset.sum_apply]
  · have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticOnNhd ?_ hU
    have hin : ∀ k, DifferentiableOn ℂ
        (fun s => ∑' n, OMA.S_arxiv_2111_02285.spectralTerm eigenvalue a k n s) {s : ℂ | 0 < s.re} := by
      intro k
      refine Complex.differentiableOn_tsum_of_summable_norm (hsum k) (fun n => ?_) hU (fun n s hs => ?_)
      · intro s hs
        apply DifferentiableAt.differentiableWithinAt
        have hne : s + (eigenvalue n : ℂ) ≠ 0 := by
          intro h
          have := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
          have := hpos n
          have : 0 < s.re := hs
          linarith
        unfold OMA.S_arxiv_2111_02285.spectralTerm
        exact (differentiableAt_const _).mul
          ((differentiableAt_const _).div (differentiableAt_id.add_const _) hne)
      · unfold OMA.S_arxiv_2111_02285.spectralTerm
        rw [norm_mul, Complex.norm_real]
        calc ‖a k n‖ * ‖(eigenvalue n : ℂ) / (s + eigenvalue n)‖ ≤ ‖a k n‖ * 1 :=
              mul_le_mul_of_nonneg_left (OMA.W265.bnd2 _ s (hpos n) hs) (norm_nonneg _)
          _ = ‖a k n‖ := mul_one _
    have hexp : ∀ (l : ℝ) (s : ℂ), 0 ≤ l → 0 < s.re → ‖Complex.exp (-(l : ℂ) * s)‖ ≤ 1 := by
      intro l s hl hs
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.2
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
      nlinarith
    refine Complex.differentiableOn_tsum_of_summable_norm (hsumk.mul_left 2) (fun k => ?_) hU
      (fun k s hs => ?_)
    · refine DifferentiableOn.mul ?_ (hin k)
      exact ((Complex.differentiable_exp.comp (differentiable_id.const_mul _)).sub
        (Complex.differentiable_exp.comp (differentiable_id.const_mul _))).differentiableOn
    · have hs' : 0 < s.re := hs
      rw [norm_mul]
      have h1 : ‖Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)‖ ≤ 2 := by
        calc _ ≤ ‖Complex.exp (-(left k : ℂ) * s)‖ + ‖Complex.exp (-(right k : ℂ) * s)‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hexp _ s (hlr k).1 hs') (hexp _ s (hlr k).2 hs')
          _ = 2 := by norm_num
      have h2 : ‖∑' n, OMA.S_arxiv_2111_02285.spectralTerm eigenvalue a k n s‖ ≤ ∑' n, ‖a k n‖ := by
        refine tsum_of_norm_bounded (hsum k).hasSum (fun n => ?_)
        unfold OMA.S_arxiv_2111_02285.spectralTerm
        rw [norm_mul, Complex.norm_real]
        calc ‖a k n‖ * ‖(eigenvalue n : ℂ) / (s + eigenvalue n)‖ ≤ ‖a k n‖ * 1 :=
              mul_le_mul_of_nonneg_left (OMA.W265.bnd2 _ s (hpos n) hs') (norm_nonneg _)
          _ = ‖a k n‖ := mul_one _
      exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
