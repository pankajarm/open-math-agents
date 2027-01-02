import OMAStatements.S_mo_107779_c2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_107779_c2 Finset Filter
open scoped Topology

private lemma waveNorm (n : ℕ) (x : ℝ) : |wave n x| = 1 := by
  unfold wave
  split <;> simp

private lemma stepWave (x : ℝ) (n : ℕ) :
    saw (2^n*x) = wave n x + (1/2 : ℝ)*saw (2^(n+1)*x) := by
  rw [pow_succ', mul_assoc]
  unfold wave saw
  generalize (2 : ℝ)^n*x = y
  have ha := Int.fract_nonneg y
  have hb := Int.fract_lt_one y
  unfold Int.fract at *
  split
  · have e : ⌊2*y⌋ = 2*⌊y⌋ := Int.floor_eq_iff.mpr (by
      push_cast
      constructor <;> linarith)
    rw [e]
    push_cast
    ring
  · have e : ⌊2*y⌋ = 2*⌊y⌋+1 := Int.floor_eq_iff.mpr (by
      push_cast
      constructor <;> linarith)
    rw [e]
    push_cast
    ring

private lemma errorWave (x : ℝ) (N : ℕ) :
    |saw x - ∑ n ∈ range N, (1/2 : ℝ)^n * wave n x| ≤ 2*(1/2 : ℝ)^N := by
  have exactSum (k : ℕ) :
      saw x - ∑ n ∈ range k, (1/2 : ℝ)^n * wave n x =
        (1/2 : ℝ)^k * saw (2^k*x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ← sub_sub, ih, stepWave x k, pow_succ (1/2 : ℝ)]
      ring
  rw [exactSum, abs_mul, abs_of_nonneg (show 0 ≤ (1/2 : ℝ)^N by positivity), mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  generalize (2 : ℝ)^N*x = y
  unfold saw
  rw [abs_le]
  constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y]

theorem OMA.solution : type_of% @OMA.S_mo_107779_c2.main := by
  intro x
  have hs : HasSum (fun n : ℕ => (1/2 : ℝ)^n * wave n x) (saw x) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hz : Tendsto (fun n : ℕ => 2*(1/2 : ℝ)^n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul 2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact errorWave x n
    · simpa [norm_mul, waveNorm, norm_pow] using
        (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
  refine ⟨hs, errorWave x, ?_⟩
  intro a L C q hq hq' ha
  let b : ℕ → ℝ := fun n => (a n - L*(1/2 : ℝ)^n) * wave n x
  have hb (n) : ‖b n‖ ≤ C*q^n := by
    simpa [b, norm_mul, waveNorm] using ha n
  have hg := hasSum_geometric_of_lt_one hq (show q < 1 by linarith)
  have sb : Summable b := Summable.of_norm_bounded (hg.mul_left C).summable hb
  have sa : HasSum (fun n => a n * wave n x) (L*saw x + ∑' n, b n) := by
    refine ((hs.mul_left L).add sb.hasSum).congr_fun ?_
    intro n
    dsimp [b]
    ring
  refine ⟨sa.summable, ?_⟩
  intro N
  change |(∑' n, a n * wave n x) - (L*saw x + ∑ n ∈ range N, b n)| ≤ _
  rw [sa.tsum_eq, ← sb.sum_add_tsum_nat_add N, add_sub_add_left_eq_sub, add_sub_cancel_left,
    ← Real.norm_eq_abs]
  apply ((summable_nat_add_iff N).mpr sb).hasSum.norm_le_of_bounded (hg.mul_left (C*q^N))
  intro i
  simpa only [pow_add, mul_comm (q^i), mul_assoc] using hb (i+N)
