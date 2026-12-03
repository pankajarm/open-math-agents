import OMAStatements.S_mo_290664
import Mathlib

namespace W209b
open MeasureTheory ProbabilityTheory Set

lemma meas_row {n : ℕ} (i : Fin n) :
    Measurable fun z : OMA.S_mo_290664.Edges n → ℝ => 1 + ∑ j, OMA.S_mo_290664.offDiag z i j := by
  refine measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)
  unfold OMA.S_mo_290664.offDiag
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_pi_apply _
  · exact measurable_const

lemma key {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : OMA.S_mo_290664.Edges n → Ω → ℝ)
    (hX : ∀ e, Measurable (X e)) (hInd : iIndepFun X P)
    (hUniform : ∀ e, P.map (X e) = volume.restrict (Icc (0 : ℝ) 1))
    (S : Set (OMA.S_mo_290664.Edges n → ℝ)) (hS : MeasurableSet S) :
    P ((fun ω e => X e ω) ⁻¹' S) = volume (S ∩ {z | ∀ e, z e ∈ Icc (0 : ℝ) 1}) := by
  have hm : Measurable fun ω e => X e ω := measurable_pi_lambda _ hX
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun e => (hX e).aemeasurable)).1 hInd
  simp_rw [hUniform] at hmap
  rw [← Measure.restrict_pi_pi, ← volume_pi] at hmap
  rw [← Measure.map_apply hm hS, hmap, Measure.restrict_apply hS]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_univ_pi, mem_ofPred_eq]

end W209b

open MeasureTheory ProbabilityTheory Set W209b in
theorem OMA.solution : type_of% @OMA.S_mo_290664.main := by
  intro Ω _ P _ n X hX hInd hUniform t C row
  constructor
  · refine key P n X hX hInd hUniform {z | ∀ i, row z i ≤ t} ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (meas_row i) measurable_const
  · refine key P n X hX hInd hUniform {z | ∀ i, t ≤ row z i} ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (meas_row i)

