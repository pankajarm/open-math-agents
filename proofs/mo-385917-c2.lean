import OMAStatements.S_mo_385917_c2
import Mathlib

namespace MO385917Aux

def Gf (l w : ℝ) : ℝ :=
  4 - 16 * w + 2 * w ^ 2 + 4 * l ^ 2 * w ^ 2 - 2 * l ^ 2 * w ^ 3 + l ^ 4 * w ^ 4 - l ^ 6 * w ^ 3
    - 2 * l ^ 10 * w ^ 3 + 3 * l ^ 12 * w ^ 2 + 4 * l ^ 14 * w ^ 2 - 4 * l ^ 16 * w + 2 * l ^ 16 * w ^ 2
    - 3 * l ^ 20 - 4 * l ^ 20 * w + 4 * l ^ 24

lemma F_eq (l w : ℝ) : OMA.S_mo_385917_c2.F l (l ^ 2 * w) = l ^ 4 * Gf l w := by
  unfold OMA.S_mo_385917_c2.F Gf; ring

lemma Gf_cont : Continuous (fun p : ℝ × ℝ => Gf p.1 p.2) := by
  unfold Gf; fun_prop

lemma Gf_zero (w : ℝ) : Gf 0 w = 2 * (w ^ 2 - 8 * w + 2) := by
  unfold Gf; ring

end MO385917Aux

open MO385917Aux Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_385917_c2.main := by
  refine ⟨⟨Gf, Gf_cont, F_eq, Gf_zero⟩, ?_⟩
  intro s hs δ hδ hδ1
  set r := 4 + s * √14 with hr
  have h14 : √14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h0 : Gf 0 (r - δ) * Gf 0 (r + δ) < 0 := by
    rw [Gf_zero, Gf_zero]
    have : 2 * ((r - δ) ^ 2 - 8 * (r - δ) + 2) * (2 * ((r + δ) ^ 2 - 8 * (r + δ) + 2)) =
        4 * δ ^ 2 * (δ ^ 2 - 56) := by
      rw [hr]
      have hu : (s * √14) ^ 2 = 14 := by rw [mul_pow, hs2, h14, one_mul]
      linear_combination (4 * (s * √14) ^ 2 - 56 - 8 * δ ^ 2) * hu
    rw [this]
    have : δ ^ 2 ≤ 1 := by nlinarith
    have : 0 < δ ^ 2 := by positivity
    nlinarith
  have hc : Continuous (fun l : ℝ => Gf l (r - δ) * Gf l (r + δ)) := by
    unfold Gf; fun_prop
  have hev : ∀ᶠ l in 𝓝 (0 : ℝ), Gf l (r - δ) * Gf l (r + δ) < 0 :=
    (hc.tendsto 0).eventually_lt_const h0
  filter_upwards [hev] with l hl
  have hcont : ContinuousOn (fun w => Gf l w) (Set.Icc (r - δ) (r + δ)) := by
    apply Continuous.continuousOn; unfold Gf; fun_prop
  have hle : r - δ ≤ r + δ := by linarith
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Set.Icc (r - δ) (r + δ), Gf l w = 0 := by
    rcases le_or_gt (Gf l (r - δ)) 0 with ha | ha
    · have hb : 0 ≤ Gf l (r + δ) := by nlinarith
      exact intermediate_value_Icc hle hcont ⟨ha, hb⟩
    · have hb : Gf l (r + δ) ≤ 0 := by nlinarith
      exact intermediate_value_Icc' hle hcont ⟨hb, ha.le⟩
  refine ⟨w, ?_, by rw [F_eq, hw0, mul_zero]⟩
  have hne1 : w ≠ r - δ := by
    rintro rfl; rw [hw0, zero_mul] at hl; exact lt_irrefl _ hl
  have hne2 : w ≠ r + δ := by
    rintro rfl; rw [hw0, mul_zero] at hl; exact lt_irrefl _ hl
  rw [abs_lt]
  constructor
  · have := lt_of_le_of_ne hw.1 (Ne.symm hne1); linarith
  · have := lt_of_le_of_ne hw.2 hne2; linarith
