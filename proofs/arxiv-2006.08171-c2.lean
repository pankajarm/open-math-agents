import OMAStatements.S_arxiv_2006_08171_c2
import Mathlib

namespace W05c

open OMA.S_arxiv_2006_08171_c2 MeasureTheory Filter

lemma psum (ω : Bool) (m : ℕ) :
    ∑ n ∈ Finset.range (2 * m), X n ω = 0 ∧
    ∑ n ∈ Finset.range (2 * m + 1), X n ω = ε ω := by
  induction m with
  | zero => simp [X]
  | succ m ih =>
    have e1 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    have e2 : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by ring
    have h0 : ∑ n ∈ Finset.range (2 * (m + 1)), X n ω = 0 := by
      rw [e1, Finset.sum_range_succ, ih.2]
      simp only [X, pow_succ, pow_mul]
      norm_num
    refine ⟨h0, ?_⟩
    rw [e2, Finset.sum_range_succ, ← e1, h0]
    simp only [X, pow_succ, pow_mul, e1]
    norm_num

lemma eps_abs (ω : Bool) : |ε ω| = 1 := by
  cases ω <;> simp [ε]

lemma map_not : Measure.map not μ = μ := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  simp only [μ, PMF.toMeasure_apply_fintype, Fintype.sum_bool]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [Set.indicator, ht, hf, Set.mem_preimage]

end W05c

open OMA.S_arxiv_2006_08171_c2 W05c MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · have hf : (fun ω n => -X n ω) = (fun ω n => X n ω) ∘ not := by
      funext ω n
      cases ω <;> simp [X, ε]
    rw [hf, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), map_not]
  · intro ω N
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' N
    · rw [hm, (psum ω m).1]
      simp
    · rw [hm, (psum ω m).2, eps_abs]
  · rintro ω ⟨L, hL⟩
    have h0 : Tendsto (fun m : ℕ => ∑ n ∈ Finset.range (2 * m), X n ω) atTop (nhds L) :=
      hL.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩)
    have h1 : Tendsto (fun m : ℕ => ∑ n ∈ Finset.range (2 * m + 1), X n ω) atTop (nhds L) :=
      hL.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩)
    simp only [fun m => (psum ω m).1] at h0
    simp only [fun m => (psum ω m).2] at h1
    have a := tendsto_nhds_unique tendsto_const_nhds h0
    have b := tendsto_nhds_unique tendsto_const_nhds h1
    have := eps_abs ω
    rw [b, ← a] at this
    simp at this
