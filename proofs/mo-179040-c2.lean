import OMAStatements.S_mo_179040_c2
import Mathlib

namespace P179040c2
open MeasureTheory OMA.S_mo_179040_c2

lemma charFun_reflect (ν : Measure ℝ) (t : ℝ) :
    charFun (ν.map (fun x => -x)) t = charFun ν (-t) := by
  have h := charFun_map_mul (μ := ν) (-1) t
  simpa using h

/-- A symmetric law has a real characteristic function. -/
lemma real_of_symm {ν : Measure ℝ} (h : ν.map (fun x => -x) = ν) (t : ℝ) :
    charFun ν t = ((charFun ν t).re : ℂ) := by
  have h1 : charFun ν (-t) = charFun ν t := by rw [← charFun_reflect, h]
  rw [charFun_neg] at h1
  exact (Complex.conj_eq_iff_re.mp h1).symm

/-- A probability measure with real characteristic function is symmetric. -/
lemma symm_of_real {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ} (h : ∀ t, charFun ν t = (g t : ℂ)) :
    ν.map (fun x => -x) = ν := by
  have : IsProbabilityMeasure (ν.map (fun x : ℝ => -x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_reflect, charFun_neg, h t, Complex.conj_ofReal]

lemma diff_eq_sum {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : ν.map (fun x => -x) = ν) :
    (ν.prod ν).map (fun p => p.1 - p.2) = (ν.prod ν).map (fun p => p.1 + p.2) := by
  have h1 : (ν.prod ν).map (Prod.map id (fun x : ℝ => -x)) = ν.prod ν := by
    rw [← Measure.map_prod_map ν ν measurable_id measurable_neg, Measure.map_id]
    exact congrArg (ν.prod ·) h
  conv_rhs => rw [← h1]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

lemma charFun_diff {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : ν.map (fun x => -x) = ν) (t : ℝ) :
    charFun ((ν.prod ν).map (fun p => p.1 - p.2)) t = charFun ν t ^ 2 := by
  rw [diff_eq_sum h, ProbabilityTheory.charFun_map_add_prod_eq_mul, Pi.mul_apply, sq]

/-- If the difference has no atom at zero, then `ν` has no atoms. -/
lemma no_atoms {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : (ν.prod ν).map (fun p => p.1 - p.2) {0} = 0) (x : ℝ) : ν {x} = 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at h
  have h1 : (ν.prod ν) ({x} ×ˢ {x}) = 0 := by
    refine measure_mono_null ?_ h
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [Set.mem_singleton_iff] at ha hb
    simp [ha, hb]
  rw [Measure.prod_prod] at h1
  exact mul_self_eq_zero.mp h1

lemma of_root {μ ν : Measure ℝ} (hμ : IsContinuousSymmetric μ) [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    (h1 : ∀ t, ((g t ^ 2 : ℝ) : ℂ) = charFun μ t) (h2 : ∀ t, charFun ν t = (g t : ℂ)) :
    IsDifference μ ν := by
  have := hμ.1
  have hs := symm_of_real h2
  have : IsProbabilityMeasure ((ν.prod ν).map (fun p : ℝ × ℝ => p.1 - p.2)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have he : (ν.prod ν).map (fun p => p.1 - p.2) = μ := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_diff hs, h2, ← h1]
    push_cast
    rfl
  exact ⟨⟨inferInstance, no_atoms (by rw [he]; exact hμ.2.1 0), hs⟩, he⟩

lemma to_root {μ ν : Measure ℝ} (h : IsDifference μ ν) (t : ℝ) :
    (((charFun ν t).re ^ 2 : ℝ) : ℂ) = charFun μ t := by
  have := h.1.1
  rw [← h.2, charFun_diff h.1.2.2]
  conv_rhs => rw [real_of_symm h.1.2.2 t]
  push_cast
  rfl

/-- Without zeros, the characteristic function of `ν` is the non-negative root. -/
lemma root_eq {μ ν : Measure ℝ} (h : IsDifference μ ν) (h0 : ∀ t, charFun μ t ≠ 0) (t : ℝ) :
    charFun ν t = ((Real.sqrt (charFun μ t).re : ℝ) : ℂ) := by
  have := h.1.1
  have hne : ∀ s, (charFun ν s).re ≠ 0 := fun s hs => h0 s (by rw [← to_root h s, hs]; simp)
  have hc : Continuous fun s => (charFun ν s).re := Complex.continuous_re.comp continuous_charFun
  have hpos : 0 < (charFun ν t).re := by
    by_contra hneg
    have h1 : (charFun ν 0).re = 1 := by simp
    have h2 : (0 : ℝ) ∈ Set.uIcc (charFun ν t).re (charFun ν 0).re := by
      rw [h1]
      exact Set.mem_uIcc.mpr (Or.inl ⟨not_lt.mp hneg, zero_le_one⟩)
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hc.continuousOn h2
    exact hne s hs
  rw [← to_root h t, Complex.ofReal_re, Real.sqrt_sq hpos.le]
  exact real_of_symm h.1.2.2 t

end P179040c2

open P179040c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_179040_c2.main := by
  intro μ hμ
  have nonneg : (∃ ν, OMA.S_mo_179040_c2.IsDifference μ ν) →
      ∀ t, ∃ r : ℝ, 0 ≤ r ∧ charFun μ t = (r : ℂ) := by
    rintro ⟨ν, hν⟩ t
    exact ⟨_, sq_nonneg _, (to_root hν t).symm⟩
  refine ⟨⟨?_, ?_⟩, nonneg, fun h0 => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨ν, hν⟩
    exact ⟨_, ν, to_root hν, hν.1.1, real_of_symm hν.1.2.2⟩
  · rintro ⟨g, ν, h1, h2, h3⟩
    exact ⟨ν, of_root hμ h1 h3⟩
  · rintro ⟨ν, hν⟩
    exact ⟨nonneg ⟨ν, hν⟩, ν, hν.1.1, root_eq hν h0⟩
  · rintro ⟨hr, ν, h2, h3⟩
    refine ⟨ν, of_root hμ (fun t => ?_) h3⟩
    obtain ⟨r, hr0, hr⟩ := hr t
    rw [hr, Complex.ofReal_re, Real.sq_sqrt hr0]
  · intro ν ν' hν hν'
    have := hν.1.1
    have := hν'.1.1
    apply Measure.ext_of_charFun
    funext t
    rw [root_eq hν h0, root_eq hν' h0]
