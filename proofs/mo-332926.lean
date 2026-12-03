import OMAStatements.S_mo_332926
import Mathlib

namespace OMA.W212

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

theorem kl_eq {K : Type} [MeasurableSpace K] [MeasurableSingletonClass K] (μ ν : Measure K)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (S : Finset K) (hS : μ (↑S : Set K)ᶜ = 0)
    (hpos : ∀ x ∈ S, ν {x} ≠ 0) :
    klDiv μ ν = ENNReal.ofReal (∑ x ∈ S, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) := by
  have hac : μ ≪ ν := by
    intro A hA
    apply measure_mono_null _ hS
    intro x hx hxS
    exact hpos x hxS (measure_mono_null (Set.singleton_subset_iff.mpr hx) hA)
  have hres : μ.restrict (↑S : Set K) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact hS
  have hint : Integrable (llr μ ν) μ := by
    have := (IntegrableOn.finset (μ := μ) (s := S) (f := llr μ ν))
    rwa [IntegrableOn, hres] at this
  rw [klDiv_of_ac_of_integrable hac hint]
  have h2 : ∫ x in (↑S : Set K), llr μ ν x ∂μ = ∫ x, llr μ ν x ∂μ := by rw [hres]
  rw [← h2, setIntegral_finset S IntegrableOn.finset]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [smul_eq_mul]
  congr 1
  have h3 := Measure.setLIntegral_rnDeriv hac {x}
  rw [lintegral_singleton] at h3
  have h4 : μ.rnDeriv ν x = μ {x} / ν {x} := by
    rw [ENNReal.eq_div_iff (hpos x hx) (measure_ne_top _ _), mul_comm, h3]
  simp only [llr, h4, ENNReal.toReal_div]

end OMA.W212

open Filter MeasureTheory InformationTheory in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_332926.main := by
  intro K _ _ _ _ _ μ ν S hS hSx νs hlim
  have hconv : ∀ x ∈ S, Tendsto (fun n => (νs n : Measure K).real {x}) atTop
      (𝓝 ((ν : Measure K).real {x})) := by
    intro x hx
    have hc : IsClopen ({x} : Set K) := ⟨isClosed_singleton, (hSx x hx).1⟩
    have := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
      (E := {x}) (by simp [hc.frontier_eq])
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have hνpos : ∀ x ∈ S, 0 < (ν : Measure K).real {x} := by
    intro x hx
    have h := (hSx x hx).2
    rw [measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    rw [ENNReal.coe_toReal]
    exact_mod_cast h
  have hev : ∀ᶠ n in atTop, ∀ x ∈ S, (νs n : Measure K) {x} ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro x hx
    filter_upwards [(hconv x hx).eventually (lt_mem_nhds (hνpos x hx))] with n hn
    intro h0
    simp [measureReal_def, h0] at hn
  have hlimv := OMA.W212.kl_eq (μ : Measure K) (ν : Measure K) S hS
    (fun x hx h0 => by have := hνpos x hx; simp [measureReal_def, h0] at this)
  rw [hlimv]
  refine Tendsto.congr' (f₁ := fun n => ENNReal.ofReal (∑ x ∈ S, (μ : Measure K).real {x} *
      Real.log ((μ : Measure K).real {x} / (νs n : Measure K).real {x}))) ?_
    (ENNReal.tendsto_ofReal (tendsto_finsetSum S ?_))
  · filter_upwards [hev] with n hn
    exact (OMA.W212.kl_eq _ _ S hS hn).symm
  · intro x hx
    by_cases h0 : (μ : Measure K).real {x} = 0
    · simp [h0]
    · apply Tendsto.const_mul
      apply Tendsto.log (tendsto_const_nhds.div (hconv x hx) (hνpos x hx).ne')
      exact div_ne_zero h0 (hνpos x hx).ne'
