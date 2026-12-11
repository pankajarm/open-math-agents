import OMAStatements.S_mo_394018
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_394018.main := by
  intro J y k x₀ hk hJ ε hε
  obtain ⟨δ1, hδ1, H1⟩ := hJ (ε / 2) (by linarith)
  obtain ⟨δ2, hδ2, H2⟩ := Metric.continuousAt_iff.mp hk (ε / 2) (by linarith)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro h hh hkh hpos hsupp hI hIδ
  have habs : (∫ x, |h x|) = ∫ x, h x := by
    congr 1; funext x; exact abs_of_nonneg (hpos x)
  have A := H1 h hh (by rw [habs]; exact lt_of_lt_of_le hIδ (min_le_left _ _))
  rw [habs] at A
  have hdiff : (∫ x, k x * h x) - k x₀ * (∫ x, h x) = ∫ x, (k x - k x₀) * h x := by
    rw [← integral_const_mul, ← integral_sub hkh (hh.const_mul _)]
    congr 1; funext x; ring
  have B : |(∫ x, k x * h x) - k x₀ * (∫ x, h x)| ≤ (ε / 2) * ∫ x, h x := by
    rw [hdiff, ← integral_const_mul]
    have := norm_integral_le_of_norm_le (hh.const_mul (ε / 2))
      (f := fun x => (k x - k x₀) * h x) (Filter.Eventually.of_forall (fun x => by
        show ‖(k x - k x₀) * h x‖ ≤ ε / 2 * h x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos x)]
        by_cases hx : min δ1 δ2 ≤ |x - x₀|
        · rw [hsupp x hx]; simp
        · have hx' : |x - x₀| < min δ1 δ2 := lt_of_not_ge hx
          have := H2 (show dist x x₀ < δ2 by
            rw [Real.dist_eq]; exact lt_of_lt_of_le hx' (min_le_right _ _))
          rw [Real.dist_eq] at this
          exact mul_le_mul_of_nonneg_right this.le (hpos x)))
    simpa [Real.norm_eq_abs] using this
  have key : |J (y + h) - J y - k x₀ * ∫ x, h x| ≤ ε * ∫ x, h x := by
    set I := ∫ x, h x
    set K := ∫ x, k x * h x
    have := abs_add_le (J (y + h) - J y - K) (K - k x₀ * I)
    have e : J (y + h) - J y - K + (K - k x₀ * I) = J (y + h) - J y - k x₀ * I := by ring
    rw [e] at this
    linarith
  have e2 : (J (y + h) - J y) / (∫ x, h x) - k x₀
      = (J (y + h) - J y - k x₀ * ∫ x, h x) / (∫ x, h x) := by
    field_simp
  rw [e2, abs_div, abs_of_pos hI, div_le_iff₀ hI]
  exact key
