import OMAStatements.S_arxiv_2407_20169_c2
import Mathlib

namespace KD1CubeCut

open MeasureTheory

theorem cube_eq (d : ℕ) (s : ℝ) :
    OMA.S_arxiv_2407_20169_c2.cube d s =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹'
        Set.Icc (fun _ => (0 : ℝ)) (fun _ => s) := by
  ext x
  simp only [OMA.S_arxiv_2407_20169_c2.cube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
    Pi.le_def]
  constructor
  · intro h; exact ⟨fun j => (h j).1, fun j => (h j).2⟩
  · intro h j; exact ⟨h.1 j, h.2 j⟩

theorem volume_cube (d : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (volume (OMA.S_arxiv_2407_20169_c2.cube d s)).toReal = s ^ d := by
  rw [cube_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [hs]

/-- A closed ball of radius `r` inside the cube has its centre in `[r, s - r]^d`. -/
theorem centre_bounds {d : ℕ} {s r : ℝ} {z : EuclideanSpace ℝ (Fin d)} (hr : 0 < r)
    (h : Metric.closedBall z r ⊆ OMA.S_arxiv_2407_20169_c2.cube d s) (j : Fin d) :
    r ≤ z j ∧ z j ≤ s - r := by
  have hn : ‖(EuclideanSpace.single j r : EuclideanSpace ℝ (Fin d))‖ = r := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hr]
  have h1 : z + EuclideanSpace.single j r ∈ Metric.closedBall z r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn]
  have h2 : z - EuclideanSpace.single j r ∈ Metric.closedBall z r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]
  have a1 := (h h1 j).2
  have a2 := (h h2 j).1
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, if_true] at a1 a2
  constructor <;> linarith

end KD1CubeCut

open KD1CubeCut in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_20169_c2.main := by
  intro d hd s r c u z₁ z₂ hr hu h₁ h₂
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set w : EuclideanSpace ℝ (Fin d) := (r / ‖u‖) • u with hw
  have hwn : ‖w‖ = r := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hu0), div_mul_cancel₀ _ hu0.ne']
  have huw : inner ℝ u w = r * ‖u‖ := by
    rw [hw, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  -- separation: the centres are `2r` apart along `u`
  have k1 : inner ℝ u (z₁ + w) ≤ c := by
    have : z₁ + w ∈ Metric.closedBall z₁ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hwn]
    exact (h₁ this).2
  have k2 : c ≤ inner ℝ u (z₂ - w) := by
    have : z₂ - w ∈ Metric.closedBall z₂ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hwn]
    exact (h₂ this).2
  rw [inner_add_right, huw] at k1
  rw [inner_sub_right, huw] at k2
  have kin : 2 * r * ‖u‖ ≤ inner ℝ u (z₂ - z₁) := by rw [inner_sub_right]; linarith
  have kcs : inner ℝ u (z₂ - z₁) ≤ ‖u‖ * ‖z₂ - z₁‖ := real_inner_le_norm _ _
  have hdist : 2 * r ≤ ‖z₂ - z₁‖ := by
    have : 2 * r * ‖u‖ ≤ ‖z₂ - z₁‖ * ‖u‖ := by nlinarith
    exact le_of_mul_le_mul_right this hu0
  -- coordinates of the centres
  have b1 := fun j => centre_bounds hr (fun x hx => (h₁ hx).1) j
  have b2 := fun j => centre_bounds hr (fun x hx => (h₂ hx).1) j
  set t := s - 2 * r with ht
  have j0 : Fin d := ⟨0, hd⟩
  have ht0 : 0 ≤ t := by have := b1 j0; linarith
  have hs : 0 ≤ s := by linarith
  have hsq : ‖z₂ - z₁‖ ^ 2 ≤ d * t ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ j, ‖(z₂ - z₁) j‖ ^ 2 ≤ ∑ _j : Fin d, t ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have := b1 j; have := b2 j
          have hab : |z₂ j - z₁ j| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (z₂ j - z₁ j)]
      _ = d * t ^ 2 := by simp
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have key : 2 * r ≤ d * t := by
    have e1 : 4 * r ^ 2 ≤ d * t ^ 2 := by nlinarith
    have hdt : 0 ≤ (d : ℝ) * t := mul_nonneg (by positivity) ht0
    by_contra hlt0
    have hlt := lt_of_not_ge hlt0
    have : (d * t) ^ 2 < (2 * r) ^ 2 := by nlinarith
    nlinarith
  rw [volume_cube d s hs]
  have hr2 : 0 < 2 * r := by linarith
  have ha : 0 ≤ t / (2 * r) := div_nonneg ht0 hr2.le
  have hb := one_add_mul_le_pow (a := t / (2 * r)) (by linarith) d
  have h1 : 1 ≤ (d : ℝ) * (t / (2 * r)) := by
    rw [← mul_div_assoc, le_div_iff₀ hr2]; linarith
  have hsr : s = 2 * r * (1 + t / (2 * r)) := by
    rw [mul_add, mul_div_cancel₀ _ hr2.ne']; ring
  rw [hsr, mul_pow, mul_pow]
  have hp : 0 < (2 : ℝ) ^ d * r ^ d := by positivity
  nlinarith
