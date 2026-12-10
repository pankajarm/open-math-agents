import OMAStatements.S_mo_320580
import Mathlib

namespace OMA.W271

open MeasureTheory Filter
open scoped NNReal Topology

noncomputable def filt : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq t := if t < 1 then ⊥ else ⊤
  mono' := by
    intro i j hij
    by_cases hj : j < 1
    · have hi : i < 1 := lt_of_le_of_lt hij hj
      simp [hi, hj]
    · simp only [hj, if_false]
      exact le_top
  le' := by
    intro t
    exact fun s _ => MeasurableSet.of_discrete

lemma filt_apply (t : ℝ≥0) : filt t = if t < 1 then ⊥ else ⊤ := rfl

noncomputable def X (ω : Bool) : ℝ := if ω then 3 else -3

noncomputable def MM (t : ℝ≥0) (ω : Bool) : ℝ := if 1 ≤ t then X ω else 0
noncomputable def LL (t : ℝ≥0) (ω : Bool) : ℝ := if 1 < t then X ω else 0
noncomputable def AA (t : ℝ≥0) (_ : Bool) : ℝ := if 1 ≤ t then 3 else 0

noncomputable def μ0 : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

lemma absX (ω : Bool) : |X ω| = 3 := by
  cases ω <;> norm_num [X]

lemma lv_eq : OMA.S_mo_320580.largeVariation MM LL 1 = AA := by
  funext t ω
  unfold OMA.S_mo_320580.largeVariation
  have h : (fun s : ℝ≥0 => if s ≤ t ∧ (1:ℝ) < |MM s ω - LL s ω| then |MM s ω - LL s ω| else 0)
      = fun s => if s = 1 then AA t ω else 0 := by
    funext s
    by_cases hs : s = 1
    · subst hs
      simp only [MM, LL, AA, le_refl, if_true, lt_irrefl, if_false, sub_zero, absX]
      by_cases ht : (1:ℝ≥0) ≤ t <;> simp [ht]
    · have : MM s ω - LL s ω = 0 := by
        unfold MM LL
        rcases lt_or_gt_of_ne hs with h1 | h1
        · simp [not_le.mpr h1, not_lt.mpr h1.le]
        · simp [h1.le, h1]
      simp [this, hs]
  rw [h, tsum_ite_eq]

lemma meas_any (t : ℝ≥0) (ht : ¬ t < 1) (f : Bool → ℝ) : StronglyMeasurable[filt t] f := by
  rw [filt_apply, if_neg ht]
  exact (StronglyMeasurable.of_discrete : StronglyMeasurable f)

lemma intX : ∫ ω, X ω ∂μ0 = 0 := by
  rw [μ0, PMF.integral_eq_sum]
  simp [X, Fintype.card_bool]

lemma mart : Martingale MM filt μ0 := by
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hi : i < 1
    · have : MM i = fun _ => 0 := by funext ω; simp [MM, not_le.mpr hi]
      rw [this]; exact stronglyMeasurable_const
    · exact meas_any i hi _
  · intro i j hij
    by_cases hi : i < 1
    · have hMi : MM i = fun _ => 0 := by funext ω; simp [MM, not_le.mpr hi]
      rw [hMi, filt_apply, if_pos hi]
      have : IsProbabilityMeasure μ0 := by unfold μ0; infer_instance
      rw [condExp_bot]
      by_cases hj : j < 1
      · have hMj : MM j = fun _ => 0 := by funext ω; simp [MM, not_le.mpr hj]
        simp [hMj]
      · have hMj : MM j = X := by funext ω; simp [MM, not_lt.mp hj]
        simp [hMj, intX]
    · have hj : ¬ j < 1 := fun h => hi (lt_of_le_of_lt hij h)
      have hMj : MM j = MM i := by
        funext ω; simp [MM, not_lt.mp hj, not_lt.mp hi]
      rw [hMj]
      have : IsProbabilityMeasure μ0 := by unfold μ0; infer_instance
      rw [condExp_of_stronglyMeasurable (filt.le i) (meas_any i hi _) (Integrable.of_finite)]

lemma predA : IsStronglyPredictable filt AA := by
  unfold IsStronglyPredictable
  have hset : (Set.Ici (1:ℝ≥0) ×ˢ (Set.univ : Set Bool)) =
      ⋂ n : ℕ, Set.Ioi ((n:ℝ≥0) / (n + 1)) ×ˢ Set.univ := by
    ext ⟨t, ω⟩
    simp only [Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true, Set.mem_iInter, Set.mem_Ioi]
    constructor
    · intro ht n
      refine lt_of_lt_of_le ?_ ht
      rw [div_lt_one (by positivity)]
      exact lt_add_one _
    · intro h
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show (t:ℝ) < 1 by exact_mod_cast hlt))
      have h2 := h n
      have h3 : ((n:ℝ≥0) / (n + 1) : ℝ≥0) = ((n:ℝ) / (n + 1) : ℝ) := by push_cast; rfl
      have h4 : ((n:ℝ) / (n+1)) < t := by rw [← h3]; exact_mod_cast h2
      have h5 : (n:ℝ) / (n+1) = 1 - 1 / (n+1) := by field_simp; ring
      linarith
  have hmeas : MeasurableSet[filt.predictable] (Set.Ici (1:ℝ≥0) ×ˢ (Set.univ : Set Bool)) := by
    rw [hset]
    exact MeasurableSet.iInter fun n =>
      measurableSet_predictable_Ioi_prod (MeasurableSet.univ)
  have : Function.uncurry AA = (Set.Ici (1:ℝ≥0) ×ˢ (Set.univ : Set Bool)).indicator (fun _ => (3:ℝ)) := by
    funext ⟨t, ω⟩
    simp [AA, Set.indicator]
  rw [this]
  let := filt.predictable
  exact StronglyMeasurable.indicator stronglyMeasurable_const hmeas

end OMA.W271

open MeasureTheory Filter OMA.W271 in
open scoped NNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_320580.main := by
  have : IsProbabilityMeasure μ0 := by unfold μ0; infer_instance
  refine ⟨μ0, inferInstance, filt, MM, LL, AA, mart, ?_, ?_, predA, ?_, ?_, ?_⟩
  · intro t ω
    by_cases ht : 1 ≤ t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [MM, ht, le_trans ht hs]
    · push Not at ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
      simp [MM, not_le.mpr ht, not_le.mpr (show s < 1 from hs)]
  · intro t ω
    by_cases ht : 1 < t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hs
      simp [MM, LL, ht, (show 1 < s from hs).le]
    · push Not at ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have : s < 1 := lt_of_lt_of_le hs ht
      simp [MM, LL, not_lt.mpr ht, not_le.mpr this]
  · intro ω
    refine ⟨by simp [AA], ?_⟩
    intro a b hab
    simp only [AA]
    by_cases ha : 1 ≤ a
    · simp [ha, le_trans ha hab]
    · simp only [ha, if_false]
      split_ifs <;> norm_num
  · rw [lv_eq, sub_self]
    exact martingale_zero (E := ℝ) _ _
  · refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [lv_eq]
    simp [MM, LL, AA, absX]
    norm_num
