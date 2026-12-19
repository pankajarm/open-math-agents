import OMAStatements.S_mo_444314
import Mathlib

namespace OMA.W3011.mo444314

open Filter OMA.S_mo_444314
open scoped NNReal Topology

theorem part1 (X : ℕ → Type) [∀ i, MetricSpace (X i)]
    (exterior : ∀ i, Set (X i))
    (u : ∀ i, ℂ → X i) (z : ℕ → ℂ) (C : ℕ → ℝ≥0)
    (hLip : ∀ i, LipschitzOnWith (C i) (u i) (Metric.closedBall (z i) 1))
    (hC : Tendsto (fun i => (C i : ℝ)) atTop atTop)
    (hdeep : Tendsto (fun i => Metric.infDist (u i (z i)) (exterior i)) atTop atTop)
    (r : ℝ) : ∀ᶠ i in atTop,
      r < (C i : ℝ) ∧
      r < Metric.infDist (u i (z i)) (exterior i) ∧
      Set.MapsTo (rescale (u i) (z i) (C i))
        (Metric.closedBall 0 r) (exterior i)ᶜ := by
  filter_upwards [hC.eventually_gt_atTop r, hdeep.eventually_gt_atTop r] with i h1 h2
  refine ⟨h1, h2, ?_⟩
  intro w hw hmem
  have hw' : ‖w‖ ≤ r := by simpa using hw
  have hCpos : (0 : ℝ) < (C i : ℝ) := lt_of_le_of_lt ((norm_nonneg w).trans hw') h1
  set y := z i + w / ((C i : ℝ) : ℂ) with hy
  have hdist : dist y (z i) = ‖w‖ / (C i : ℝ) := by
    rw [hy, dist_eq_norm, add_sub_cancel_left, norm_div]
    simp [abs_of_pos hCpos]
  have hyball : y ∈ Metric.closedBall (z i) 1 := by
    rw [Metric.mem_closedBall, hdist, div_le_one hCpos]
    linarith
  have hzball : z i ∈ Metric.closedBall (z i) 1 := by
    simp
  have hL := (hLip i).dist_le_mul y hyball (z i) hzball
  rw [hdist] at hL
  have hL' : dist (u i y) (u i (z i)) ≤ ‖w‖ := by
    calc dist (u i y) (u i (z i)) ≤ (C i : ℝ) * (‖w‖ / (C i : ℝ)) := hL
      _ = ‖w‖ := by field_simp
  have hinf : Metric.infDist (u i (z i)) (exterior i) ≤ dist (u i (z i)) (u i y) :=
    Metric.infDist_le_dist_of_mem hmem
  rw [dist_comm] at hinf
  linarith

end OMA.W3011.mo444314

theorem OMA.solution : type_of% @OMA.S_mo_444314.main := by
  intro X _ exterior R neck u z C hLip hC hdeep
  have P1 := OMA.W3011.mo444314.part1 X exterior u z C hLip hC hdeep
  refine ⟨P1, ?_⟩
  intro a bubble hconv
  rintro _ ⟨w, rfl⟩
  have hev : ∀ᶠ i in Filter.atTop, OMA.S_mo_444314.splitView (exterior i) (neck i) (a i)
      (OMA.S_mo_444314.rescale (u i) (z i) (C i) w) ∈
        Set.range (Sum.inl : OMA.S_mo_444314.Cylinder → OMA.S_mo_444314.Cylinder ⊕ Unit) := by
    filter_upwards [P1 ‖w‖] with i hi
    have hw : w ∈ Metric.closedBall (0 : ℂ) ‖w‖ := by simp
    have hx := hi.2.2 hw
    unfold OMA.S_mo_444314.splitView
    rw [dif_pos hx]
    exact ⟨_, rfl⟩
  exact isClosed_range_inl.mem_of_tendsto (hconv w) hev
