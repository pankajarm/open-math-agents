-- corrects: mo-81728
import Mathlib

/-!
# Probability of overlapping of N periodic tasks with random uniform phases

Source: https://mathoverflow.net/questions/81728 (Petar Ivanov, 2011-11-23).

The parent statement `mo-81728` (flagged in community_review.json and issue #189137, PR #175179)
computed only the one-dimensional Lebesgue measure of `[0, p] union [1 - p, 1]` on `[0, 1]`,
omitting the N-task probability space, the threshold `m`, and the general `(N, t, l, m)` overlap
probability.

This corrected edition formalizes the exact N-task periodic-overlap probability model on the
phase space `[0, t)^N` under the uniform product probability measure `phaseMeasure N t`: each
task `i in Fin N` has period `t > 0`, duration `l > 0`, and independent uniform start phase
`x i in [0, t)`, and runs at time `tau` iff `tau in [x i + k * t, x i + k * t + l)` for some
integer `k`. Writing `overlapProb N m t l` for the probability that some time `tau` has at least
`m` tasks running simultaneously, `main` establishes:
1. Measurability and probability range (`0 <= overlapProb <= 1`, and `= 1` when `l >= t`).
2. Exact formula for `m = 1`: `overlapProb N 1 t l = 1`.
3. Exact closed-form formula for `m = 2` (Stevens circular-spacing formula) for all `N >= 2`
   and `0 < l <= t`:
     `overlapProb N 2 t l = 1 - (max 0 (1 - N * (l / t))) ^ (N - 1)`.
4. Exact closed-form formula for `m = N` (Stevens circle-covering inclusion-exclusion formula)
   for all `N >= 1` and `0 < l <= t`:
     `overlapProb N N t l = sum_{k=1}^N (-1)^(k-1) C(N, k) (max 0 (1 - k * (1 - l / t)))^(N - 1)`
   (which collapses to `N * (l / t)^(N - 1)` whenever `0 < l <= t / 2`).
5. Exact deterministic pigeonhole certainty threshold: whenever `(m - 1) < N * (l / t)`,
   `overlapProb N m t l = 1`.
6. Universal two-sided explicit estimates for ALL `N >= 1`, `1 <= m <= N`, `0 < l <= t`:
   - Fixed-time binomial lower bound: `binomTail N m (l / t) <= overlapProb N m t l`.
   - Start-point union upper bound: `overlapProb N m t l <= N * binomTail (N - 1) (m - 1) (l / t)`.
   - Glaz-Naus-Alm first-entry scan-statistic upper bound:
       `overlapProb N m t l <= binomTail N m (l / t) + N * C(N - 1, m - 1) * (l / t)^(m - 1) * (1 - l / t)^(N - m)`
     (which yields a nontrivial upper bound strictly below `1` even at the source example
     `N = 30, t = 30, l = 5, m = 10`, alongside the fixed-time binomial lower bound).

Earlier work:
- MathOverflow 81728 answers (2011-2012): `John Jiang` (#81743, 2011-11-23) suggested a circular
  arc model with a union bound and Brownian-bridge heuristic (using circumference `t + l` rather
  than period `t`); `sbacallado` (#81744, 2011-11-23) identified the unit-circle reduction and
  quoted Feller Vol. II's `[0, 1]` interval formula for `m = 2` as an approximation; `Alex Levine`
  (#95390, 2012-04-27) computed an integrated single-instant expectation.
- Upstream parent PR #175179 (`@Genbox`) formalized only the two-interval volume on `[0, 1]`.
- Review issue #189137 (`@CydeWeys`, 2026-12-04) and its comments contained prose review
  discussion only and no Lean formalization or proof of the general `(N, t, l, m)` problem.
-/

namespace OMA.S_mo_81728_c2

/-- Uniform probability measure on one period `[0, t)`. -/
noncomputable def unifPeriod (t : ℝ) : MeasureTheory.Measure ℝ :=
  (ENNReal.ofReal t)⁻¹ • MeasureTheory.volume.restrict (Set.Ico 0 t)

/-- Product probability measure of `N` independent uniform start phases on `[0, t)^N`. -/
noncomputable def phaseMeasure (N : ℕ) (t : ℝ) : MeasureTheory.Measure (Fin N → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin N => unifPeriod t)

/-- Task with period `t`, duration `l`, and start phase `start` is active at time `time`. -/
def isRunning (t l start time : ℝ) : Prop :=
  ∃ k : ℤ, start + (k : ℝ) * t ≤ time ∧ time < start + (k : ℝ) * t + l

/-- Event that at some time `tau`, at least `m` of the `N` periodic tasks run simultaneously. -/
noncomputable def overlapEvent (N m : ℕ) (t l : ℝ) : Set (Fin N → ℝ) :=
  open Classical in
  {x | ∃ τ : ℝ, m ≤ (Finset.univ.filter (fun i : Fin N => isRunning t l (x i) τ)).card}

/-- Probability under `phaseMeasure N t` that at least `m` of the `N` tasks overlap. -/
noncomputable def overlapProb (N m : ℕ) (t l : ℝ) : ℝ :=
  ((phaseMeasure N t) (overlapEvent N m t l)).toReal

/-- Binomial upper tail `P(Bin(n, p) >= m)`. -/
def binomTail (n m : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Exact closed formulas for `m = 1`, `m = 2`, `m = N`, exact pigeonhole threshold, and
universal two-sided binomial / Glaz-Naus-Alm scan-statistic bounds for `overlapProb N m t l`. -/
theorem main :
    (∀ (N m : ℕ) (t l : ℝ), 1 ≤ N → 1 ≤ m → m ≤ N → 0 < t → 0 < l →
      MeasurableSet (overlapEvent N m t l) ∧
      0 ≤ overlapProb N m t l ∧ overlapProb N m t l ≤ 1 ∧
      (t ≤ l → overlapProb N m t l = 1)) ∧
    (∀ (N : ℕ) (t l : ℝ), 1 ≤ N → 0 < t → 0 < l → l ≤ t →
      overlapProb N 1 t l = 1) ∧
    (∀ (N : ℕ) (t l : ℝ), 2 ≤ N → 0 < t → 0 < l → l ≤ t →
      overlapProb N 2 t l = 1 - (max (0 : ℝ) (1 - (N : ℝ) * (l / t))) ^ (N - 1)) ∧
    (∀ (N : ℕ) (t l : ℝ), 1 ≤ N → 0 < t → 0 < l → l ≤ t →
      overlapProb N N t l =
        ∑ k ∈ Finset.Icc 1 N,
          (-1 : ℝ) ^ (k - 1) * (N.choose k : ℝ) *
            (max (0 : ℝ) (1 - (k : ℝ) * (1 - l / t))) ^ (N - 1)) ∧
    (∀ (N m : ℕ) (t l : ℝ), 1 ≤ N → 1 ≤ m → m ≤ N → 0 < t → 0 < l → l ≤ t →
      ((m - 1 : ℕ) : ℝ) < (N : ℝ) * (l / t) →
      overlapProb N m t l = 1) ∧
    (∀ (N m : ℕ) (t l : ℝ), 1 ≤ N → 1 ≤ m → m ≤ N → 0 < t → 0 < l → l ≤ t →
      binomTail N m (l / t) ≤ overlapProb N m t l ∧
      overlapProb N m t l ≤ (N : ℝ) * binomTail (N - 1) (m - 1) (l / t) ∧
      overlapProb N m t l ≤
        binomTail N m (l / t) +
          (N : ℝ) * ((N - 1).choose (m - 1) : ℝ) *
            (l / t) ^ (m - 1) * (1 - l / t) ^ (N - m)) := by
  sorry

end OMA.S_mo_81728_c2
