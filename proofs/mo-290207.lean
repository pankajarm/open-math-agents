import OMAStatements.S_mo_290207
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem x216w7_closed {d m n : ℕ} (f : Fin m → MvPolynomial (Fin d) ℝ)
    (g : Fin n → MvPolynomial (Fin d) ℝ) : IsClosed (OMA.S_mo_290207.semialgebraicSet f g) := by
  have : OMA.S_mo_290207.semialgebraicSet f g =
      (⋂ j, {x | MvPolynomial.eval x (f j) = 0}) ∩ ⋂ k, {x | MvPolynomial.eval x (g k) ≤ 0} := by
    ext x; simp [OMA.S_mo_290207.semialgebraicSet]
  rw [this]
  exact (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).inter
    (isClosed_iInter fun k => isClosed_le (MvPolynomial.continuous_eval _) continuous_const)

theorem OMA.solution : type_of% @OMA.S_mo_290207.main := by
  intro d m n f g
  have hc := x216w7_closed f g
  refine ⟨hc, fun hb => Metric.isCompact_of_isClosed_isBounded hc hb, ?_⟩
  intro φ hφ
  have hD : MeasurableSet (OMA.S_mo_290207.semialgebraicSet f g) := hc.measurableSet
  have hs : MeasurableSet {p : (Fin d → ℝ) × ℝ |
      p.1 ∈ OMA.S_mo_290207.semialgebraicSet f g ∧ 0 ≤ p.2 ∧ p.2 ≤ φ p.1} := by
    refine (measurable_fst hD).inter ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hφ.comp measurable_fst)))
  rw [Measure.prod_apply hs, ← lintegral_indicator hD]
  congr 1
  funext x
  by_cases hx : x ∈ OMA.S_mo_290207.semialgebraicSet f g
  · rw [Set.indicator_of_mem hx]
    have : Prod.mk x ⁻¹' {p : (Fin d → ℝ) × ℝ |
        p.1 ∈ OMA.S_mo_290207.semialgebraicSet f g ∧ 0 ≤ p.2 ∧ p.2 ≤ φ p.1} = Set.Icc 0 (φ x) := by
      ext y; simp [hx]
    rw [this, Real.volume_Icc, sub_zero]
  · rw [Set.indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' {p : (Fin d → ℝ) × ℝ |
        p.1 ∈ OMA.S_mo_290207.semialgebraicSet f g ∧ 0 ≤ p.2 ∧ p.2 ≤ φ p.1} = ∅ := by
      ext y; simp [hx]
    rw [this, measure_empty]
