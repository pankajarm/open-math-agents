import OMAStatements.S_mo_434533_c2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory OMA.S_mo_434533_c2

private lemma expandMass {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (u : X → ℝ) (hu : Integrable u μ)
    (h2 : Integrable (fun x => u x ^ 2) μ) (a : ℝ) :
    mass μ u a = (∫ x, u x ^ 2 ∂μ) - 2 * a * (∫ x, u x ∂μ) + a ^ 2 := by
  have h : (fun x => (u x - a) ^ 2) = fun x => u x ^ 2 - 2 * a * u x + a ^ 2 := by
    funext x
    ring
  have hsub : Integrable (fun x => u x ^ 2 - 2 * a * u x) μ := h2.sub (hu.const_mul (2 * a))
  unfold mass
  rw [h, integral_add hsub (integrable_const (a ^ 2)),
      integral_sub h2 (hu.const_mul _), integral_const_mul, integral_const]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_434533_c2.main := by
  intro V X _ _ μ _ s t δ C f E gap h1 h2 hav hs ht
  let m (v : V) := ∫ x, f v x ∂μ
  let M (v : V) := ∫ x, f v x ^ 2 ∂μ
  let A (v : V) := m v ^ 2
  have hvar : (∑ v, A v) ≤ ∑ v, M v := by
    apply Finset.sum_le_sum
    intro v _
    have hz : 0 ≤ mass μ (f v) (m v) := integral_nonneg fun x => sq_nonneg _
    rw [expandMass μ (f v) (h1 v) (h2 v)] at hz
    change 0 ≤ M v - 2 * m v * m v + m v ^ 2 at hz
    unfold A
    linarith
  have hedge (g : Equiv.Perm V) (hg : localBound μ f E C g) :
      4 * (∑ v, M v) - 4 * (∑ v, A v) + (∑ v, (m v - m (g v)) ^ 2) ≤
        4 * C * ∑ v, E v := by
    have h (v : V) :
        2 * (M v + M (g v)) - 2 * (A v + A (g v)) + (m v - m (g v)) ^ 2 ≤
          2 * C * (E v + E (g v)) := by
      have hv := hg v
      dsimp only at hv
      rw [expandMass μ _ (h1 v) (h2 v), expandMass μ _ (h1 (g v)) (h2 (g v))] at hv
      unfold A M m
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ => h v
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Equiv.sum_comp g M, Equiv.sum_comp g A, Equiv.sum_comp g E] at hsum
    linarith
  have hpos : 0 ≤ ∑ v, A v := Finset.sum_nonneg fun v _ => sq_nonneg _
  have low := mul_le_mul_of_nonneg_right (min_le_left (8 : ℝ) δ) (sub_nonneg.mpr hvar)
  have high := mul_le_mul_of_nonneg_right (min_le_right (8 : ℝ) δ) hpos
  have hgap := gap m hav
  change δ * (∑ v, A v) ≤ _ at hgap
  change min 8 δ * (∑ v, M v) ≤ _
  linarith [hedge s hs, hedge t ht]
