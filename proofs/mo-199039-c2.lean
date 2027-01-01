import OMAStatements.S_mo_199039_c2

open MeasureTheory Filter
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_199039_c2.main := by
  intro Ω E _ μ _ X p hX hc b hb hs
  choose d hd hmod using fun n => hc (b n) (hb n)
  let r := fun n => 2 / d n
  have hr (n : ℕ) : 0 < r n := div_pos two_pos (hd n)
  have tail (n : ℕ) (f : E) (hf : p f ≤ 1) : μ.real {ω | r n < |X f ω|} ≤ 2 * b n := by
    let ν := μ.map (X f)
    have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hX f).aemeasurable
    have he : μ.real {ω | r n < |X f ω|} = ν.real {x | r n < |x|} := by
      unfold Measure.real ν
      rw [Measure.map_apply (hX f) (measurableSet_lt measurable_const (continuous_abs.measurable))]
      rfl
    rw [he]
    refine (measureReal_abs_gt_le_integral_charFun (μ := ν) (hr n)).trans ?_
    have hi : 2 * (r n)⁻¹ = d n := by unfold r; rw [inv_div]; ring
    rw [neg_mul, hi]
    have hI : ‖∫ t in -(d n)..d n, 1 - charFun ν t‖ ≤ b n * |d n - -(d n)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le (by linarith [hd n] : -d n ≤ d n)] at ht
      apply hmod n f t
      exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans (abs_le.mpr ⟨ht.1.le,ht.2⟩)
    refine (mul_le_mul_of_nonneg_left hI (mul_nonneg (by norm_num) (hr n).le)).trans ?_
    rw [abs_of_pos (by linarith [hd n] : 0 < d n - -d n)]
    have := hd n
    unfold r
    apply le_of_eq
    field_simp
    <;> ring
  refine ⟨r,hr,tail,?_⟩
  intro f hf
  let A := fun n => {ω | r n < |X (f n) ω|}
  have hsum : (∑' n, μ (A n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (hs.mul_left 2).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum ?_)
    intro n
    have h := ENNReal.ofReal_le_ofReal (tail n (f n) (hf n))
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  have bound : ∀ᶠ n in atTop, |X (f n) ω| ≤ r n := hω.mono fun _ hn => le_of_not_gt hn
  refine ⟨bound,fun w hw => hw.of_norm_bounded_eventually_nat ?_⟩
  filter_upwards [bound] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hn.trans (le_abs_self _))) (sq_nonneg _)
