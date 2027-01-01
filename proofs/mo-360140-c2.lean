import OMAStatements.S_mo_360140_c2
import Mathlib

namespace W3fMo360140

open MeasureTheory Metric Pointwise OMA.S_mo_360140_c2

theorem vol_nonneg (d : ℕ) : 0 ≤ vol d := by
  apply div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
  exact (Real.Gamma_pos_of_pos (by positivity)).le

theorem volume_closedBall' (d : ℕ) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) : volume (closedBall x r) = ENNReal.ofReal (r ^ d) * ENNReal.ofReal (vol d) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_pow hr]
  rfl

theorem bound (d : ℕ) (hd : 0 < d) (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : Bornology.IsBounded A) :
    volume A ≤ ENNReal.ofReal (diam A ^ d) * ENNReal.ofReal (vol d) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hsub : A ⊆ closedBall x (diam A) := fun y hy =>
      mem_closedBall.mpr (dist_le_diam_of_mem hA hy hx)
    calc volume A ≤ volume (closedBall x (diam A)) := measure_mono hsub
      _ = ENNReal.ofReal (diam A ^ d) * ENNReal.ofReal (vol d) :=
          volume_closedBall' d hd x diam_nonneg

end W3fMo360140

open W3fMo360140 MeasureTheory Metric Pointwise OMA.S_mo_360140_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_360140_c2.main := by
  intro d hd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨bound d hd, fun x r hr => ⟨Metric.diam_closedBall_eq x hr.le,
    volume_closedBall' d hd x hr.le⟩, fun A s y hs hA => ⟨?_, ?_⟩⟩
  · have hfin : volume A ≠ ⊤ := hA.measure_lt_top.ne
    have hvol : volume (s • A) = ENNReal.ofReal (|s| ^ d) * volume A := by
      rw [Measure.addHaar_smul volume s A, finrank_euclideanSpace, Fintype.card_fin, abs_pow]
    have hdiam : diam (s • A) = |s| * diam A := by
      rw [diam_smul₀]
      simp [Real.norm_eq_abs]
    rw [hvol, hdiam, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      abs_of_pos hs, mul_pow]
    rw [mul_div_mul_left _ _ (by positivity : (s : ℝ) ^ d ≠ 0)]
  · have hiso : Isometry (fun z : EuclideanSpace ℝ (Fin d) => y + z) :=
      Isometry.of_dist_eq fun a b => by simp [dist_eq_norm]
    have hpre : (fun z : EuclideanSpace ℝ (Fin d) => y + z) '' A
        = (fun z : EuclideanSpace ℝ (Fin d) => -y + z) ⁻¹' A := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
      · intro hz
        exact ⟨-y + z, hz, by abel⟩
    rw [hiso.diam_image, hpre, measure_preimage_add]
