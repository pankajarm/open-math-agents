import OMAStatements.S_mo_115747_c2
import Mathlib

namespace W4

open MeasureTheory OMA.S_mo_115747_c2

lemma key_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog x + Real.negMulLog y - Real.negMulLog (x + y) ≤ (x + y) * Real.log 2 := by
  have h1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h2 : Real.negMulLog ((x + y) * (1/2)) = (1/2) * Real.negMulLog (x + y) + (x + y) * Real.negMulLog (1/2) :=
    Real.negMulLog_mul _ _
  have h3 : Real.negMulLog (1/2 : ℝ) = (1/2) * Real.log 2 := by
    simp [Real.negMulLog, Real.log_inv]
  simp only [smul_eq_mul] at h1
  have h4 : (1/2 : ℝ) * x + 1/2 * y = (x + y) * (1/2) := by ring
  rw [h4, h2, h3] at h1
  nlinarith

lemma key_lt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    Real.negMulLog x + Real.negMulLog y - Real.negMulLog (x + y) < (x + y) * Real.log 2 := by
  have h1 := Real.strictConcaveOn_negMulLog.2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) hxy
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have h2 : Real.negMulLog ((x + y) * (1/2)) = (1/2) * Real.negMulLog (x + y) + (x + y) * Real.negMulLog (1/2) :=
    Real.negMulLog_mul _ _
  have h3 : Real.negMulLog (1/2 : ℝ) = (1/2) * Real.log 2 := by
    simp [Real.negMulLog, Real.log_inv]
  simp only [smul_eq_mul] at h1
  have h4 : (1/2 : ℝ) * x + 1/2 * y = (x + y) * (1/2) := by ring
  rw [h4, h2, h3] at h1
  nlinarith

lemma observe_meas (s : ℝ) (b : Bool) : Measurable (observe s b) := by
  cases b
  · exact (measurable_fst.prodMk (measurable_snd.add_const s))
  · exact ((measurable_fst.add_const s).prodMk measurable_snd)

lemma joint_nonneg (μ : Measure ℝ) (s : ℝ) {n : ℕ} (f : ℝ × ℝ → Fin n) (b : Bool) (k : Fin n) :
    0 ≤ joint μ s f b k := by
  unfold joint; positivity

lemma sum_joint (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) {n : ℕ} (f : ℝ × ℝ → Fin n)
    (hf : Measurable f) (b : Bool) : ∑ k, joint μ s f b k = 1 / 2 := by
  unfold joint
  rw [← Finset.sum_div]
  have := sum_measureReal_preimage_singleton (μ := μ.prod μ) (Finset.univ : Finset (Fin n))
    (f := f ∘ observe s b)
    (fun y _ => (hf.comp (observe_meas s b)) (measurableSet_singleton y))
  simp only [Finset.coe_univ, Set.preimage_univ, probReal_univ] at this
  rw [show (fun k => (μ.prod μ).real {p | f (observe s b p) = k}) =
    fun k => (μ.prod μ).real ((f ∘ observe s b) ⁻¹' {k}) from rfl, this]

lemma sum_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) {n : ℕ} (f : ℝ × ℝ → Fin n)
    (hf : Measurable f) :
    (∑ k, (Real.negMulLog (joint μ s f false k) + Real.negMulLog (joint μ s f true k) -
    Real.negMulLog (joint μ s f false k + joint μ s f true k))) ≤ Real.log 2 := by
  calc _ ≤ ∑ k, (joint μ s f false k + joint μ s f true k) * Real.log 2 :=
        Finset.sum_le_sum fun k _ => key_le _ _ (joint_nonneg ..) (joint_nonneg ..)
    _ = Real.log 2 := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_joint μ s f hf, sum_joint μ s f hf]
        ring

lemma exists_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h) :
    ∃ k : ℤ, 0 < μ (Set.Ico (k * h) ((k + 1) * h)) := by
  by_contra hc
  push Not at hc
  have hz : ∀ k : ℤ, μ (Set.Ico (k * h) ((k + 1) * h)) = 0 := fun k => le_antisymm (hc k) bot_le
  have hU : (⋃ k : ℤ, Set.Ico ((k:ℝ) * h) ((k + 1) * h)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    refine ⟨⌊x / h⌋, ?_, ?_⟩
    · have := Int.floor_le (x / h)
      rwa [le_div_iff₀ hh] at this
    · have := Int.lt_floor_add_one (x / h)
      rwa [div_lt_iff₀ hh] at this
  have : μ Set.univ = 0 := by
    rw [← hU]; exact measure_iUnion_null hz
  simp at this

lemma diag_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (hs : 0 < s) :
    0 < (μ.prod μ).real {p : ℝ × ℝ | |p.1 - p.2| < s} := by
  obtain ⟨k, hk⟩ := exists_pos μ s hs
  set I := Set.Ico ((k:ℝ) * s) ((k + 1) * s)
  have hsub : I ×ˢ I ⊆ {p : ℝ × ℝ | |p.1 - p.2| < s} := by
    rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    simp only [Set.mem_ofPred_eq, abs_sub_lt_iff]
    constructor <;> nlinarith
  have hpos : 0 < (μ.prod μ) (I ×ˢ I) := by
    rw [Measure.prod_prod]; exact ENNReal.mul_pos hk.ne' hk.ne'
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono hsub)).ne' (measure_ne_top _ _)

noncomputable def half (p : ℝ × ℝ) : Fin 2 := if p.1 < p.2 then 0 else 1

lemma half_meas : Measurable half := by
  unfold half
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const measurable_const

lemma joint_ne (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (hs : 0 < s) :
    joint μ s half false 0 ≠ joint μ s half true 0 := by
  unfold joint
  have hA : {p | half (observe s false p) = 0} = {p : ℝ × ℝ | p.1 < p.2 + s} := by
    ext p; simp [half, observe]
  have hC : {p | half (observe s true p) = 0} = {p : ℝ × ℝ | p.1 + s < p.2} := by
    ext p; simp [half, observe]
  rw [hA, hC]
  have hD := diag_pos μ s hs
  have hsub : {p : ℝ × ℝ | p.1 + s < p.2} ∪ {p : ℝ × ℝ | |p.1 - p.2| < s} ⊆
      {p : ℝ × ℝ | p.1 < p.2 + s} := by
    rintro p (hp | hp)
    · simp only [Set.mem_ofPred_eq] at hp ⊢; linarith
    · simp only [Set.mem_ofPred_eq, abs_sub_lt_iff] at hp ⊢; linarith
  have hdisj : Disjoint {p : ℝ × ℝ | p.1 + s < p.2} {p : ℝ × ℝ | |p.1 - p.2| < s} := by
    rw [Set.disjoint_left]
    intro p hp hq
    simp only [Set.mem_ofPred_eq, abs_sub_lt_iff] at hp hq; linarith
  have hmD : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| < s} :=
    measurableSet_lt ((measurable_fst.sub measurable_snd).abs) measurable_const
  have hU := measureReal_union (μ := μ.prod μ) hdisj hmD
  have hmono := measureReal_mono (μ := μ.prod μ) hsub
  intro h
  linarith

theorem sol_W4 : type_of% @OMA.S_mo_115747_c2.main := by
  intro μ hμ _ _ t ht
  refine ⟨fun s _ _ n f hf => ?_, t, ht, le_rfl, 2, half, half_meas, ?_⟩
  · unfold score condEntropy
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [neg_le_neg_iff, div_le_one hl]
    exact sum_bound μ s f hf
  · unfold score condEntropy
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [neg_lt_neg_iff, div_lt_one hl]
    calc _ < ∑ k, (joint μ t half false k + joint μ t half true k) * Real.log 2 := by
          apply Finset.sum_lt_sum
          · exact fun k _ => key_le _ _ (joint_nonneg ..) (joint_nonneg ..)
          · exact ⟨0, Finset.mem_univ _, key_lt _ _ (joint_nonneg ..) (joint_nonneg ..)
              (joint_ne μ t ht)⟩
      _ = Real.log 2 := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_joint μ t half half_meas,
            sum_joint μ t half half_meas]
          ring

end W4

theorem OMA.solution : type_of% @OMA.S_mo_115747_c2.main := W4.sol_W4
