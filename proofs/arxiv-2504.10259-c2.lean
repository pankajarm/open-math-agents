import OMAStatements.S_arxiv_2504_10259_c2
import Mathlib

namespace OMA.P_arxiv_2504_10259_c2

open Filter Topology OMA.S_arxiv_2504_10259_c2

lemma tikh_norm_le {ι : Type} (a m : ι → ℂ) (α : ℝ) (hα : 0 < α) (k : ι) :
    ‖tikh a m α k‖ ≤ ‖a k‖ * ‖m k‖ / α := by
  unfold tikh
  rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  apply div_le_div_of_nonneg_left (by positivity) hα
  nlinarith [sq_nonneg ‖a k‖]

lemma tikh_cont {ι : Type} (a m : ι → ℂ) (k : ι) :
    ContinuousOn (fun α => tikh a m α k) (Set.Ioi 0) := by
  unfold tikh
  apply ContinuousOn.div continuousOn_const
  · exact (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
  · intro α hα
    have : (0 : ℝ) < ‖a k‖ ^ 2 + α := by have := Set.mem_Ioi.mp hα; positivity
    exact_mod_cast this.ne'

lemma gap_le {ι : Type} [Fintype ι] (a b m : ι → ℂ) (α : ℝ) (hα : 0 < α) :
    gap a b m α ≤ (∑ k, (‖a k‖ * ‖m k‖ + ‖b k‖ * ‖m k‖) ^ 2) / α ^ 2 := by
  unfold gap
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  have h1 := tikh_norm_le a m α hα k
  have h2 := tikh_norm_le b m α hα k
  have h3 : ‖tikh a m α k - tikh b m α k‖ ≤ (‖a k‖ * ‖m k‖ + ‖b k‖ * ‖m k‖) / α := by
    calc _ ≤ ‖tikh a m α k‖ + ‖tikh b m α k‖ := norm_sub_le _ _
      _ ≤ ‖a k‖ * ‖m k‖ / α + ‖b k‖ * ‖m k‖ / α := add_le_add h1 h2
      _ = _ := by ring
  rw [← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

lemma gap_tendsto {ι : Type} [Fintype ι] (a b m : ι → ℂ) :
    Tendsto (gap a b m) atTop (𝓝 0) := by
  set C := ∑ k, (‖a k‖ * ‖m k‖ + ‖b k‖ * ‖m k‖) ^ 2
  have hlim : Tendsto (fun α : ℝ => C / α ^ 2) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (n := 2) (by norm_num)).comp (tendsto_id (α := ℝ))
    exact Tendsto.div_atTop tendsto_const_nhds this
  apply squeeze_zero' (Eventually.of_forall fun α => Finset.sum_nonneg fun k _ => by positivity)
  · filter_upwards [eventually_gt_atTop 0] with α hα
    exact gap_le a b m α hα
  · exact hlim

lemma norm_tendsto {ι : Type} [Fintype ι] (a m : ι → ℂ) :
    Tendsto (fun α => ∑ k, ‖tikh a m α k‖ ^ 2) atTop (𝓝 0) := by
  have h := gap_tendsto a 0 m
  refine h.congr' ?_
  filter_upwards with α
  unfold gap
  congr 1; ext k
  simp [tikh]

theorem choice {ι : Type} [Fintype ι] (a b m : ι → ℂ) (α₀ : ℝ) (h0 : 0 < α₀) (δ : ℝ)
    (hδ : 0 < δ) (hle : δ ≤ gap a b m α₀) : ∃ α, α₀ ≤ α ∧ gap a b m α = δ := by
  obtain ⟨α₁, hα₁⟩ := ((gap_tendsto a b m).eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  set β := max α₀ α₁
  have hβ : gap a b m β < δ := hα₁ β (le_max_right _ _)
  have hcont : ContinuousOn (gap a b m) (Set.Icc α₀ β) := by
    apply ContinuousOn.mono _ (fun x hx => Set.mem_Ioi.mpr (lt_of_lt_of_le h0 hx.1))
    unfold gap
    exact continuousOn_finsetSum _ fun k _ =>
      (((tikh_cont a m k).sub (tikh_cont b m k)).norm).pow 2
  obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc' (le_max_left _ _) hcont ⟨hβ.le, hle⟩
  exact ⟨c, hc.1, hcv⟩

lemma tikh_cont0 {ι : Type} (a m : ι → ℂ) (k : ι) (ha : a k ≠ 0) :
    ContinuousOn (fun α => tikh a m α k) (Set.Ici 0) := by
  unfold tikh
  apply ContinuousOn.div continuousOn_const
  · exact (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
  · intro α hα
    have h1 : 0 < ‖a k‖ := norm_pos_iff.mpr ha
    have : (0 : ℝ) < ‖a k‖ ^ 2 + α := by have := Set.mem_Ici.mp hα; positivity
    exact_mod_cast this.ne'

lemma tikh_zero {ι : Type} (a m : ι → ℂ) (k : ι) (ha : a k ≠ 0) :
    tikh a m 0 k = m k / a k := by
  unfold tikh
  have hs : star (a k) ≠ 0 := star_ne_zero.mpr ha
  have e : (((‖a k‖ ^ 2 + 0 : ℝ)) : ℂ) = a k * star (a k) := by
    rw [add_zero, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e]
  field_simp

lemma gap_zero {ι : Type} [Fintype ι] (a b m : ι → ℂ) (h : ∀ k, a k ≠ 0 ∧ b k ≠ 0) :
    Tendsto (gap a b m) (𝓝[>] 0) (𝓝 (∑ k, ‖m k / a k - m k / b k‖ ^ 2)) := by
  have hcont : ContinuousOn (gap a b m) (Set.Ici 0) := by
    unfold gap
    exact continuousOn_finsetSum _ fun k _ =>
      (((tikh_cont0 a m k (h k).1).sub (tikh_cont0 b m k (h k).2)).norm).pow 2
  have hv : gap a b m 0 = ∑ k, ‖m k / a k - m k / b k‖ ^ 2 := by
    unfold gap
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tikh_zero a m k (h k).1, tikh_zero b m k (h k).2]
  rw [← hv]
  exact ((hcont 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self).tendsto

end OMA.P_arxiv_2504_10259_c2

open OMA.P_arxiv_2504_10259_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_10259_c2.main := by
  intro ι _ a b m
  exact ⟨norm_tendsto a m, gap_tendsto a b m, gap_zero a b m,
    fun α₀ h0 δ hδ hle => choice a b m α₀ h0 δ hδ hle⟩
