-- corrects: mo-198338
import Mathlib

/-!
# Rademacher-average tail bound, McDiarmid bound on E[S], and comparison with Hoeffding's inequality

Source: https://mathoverflow.net/questions/198338 (Manuel Schmidt, 2015-02-24).

The parent statement `mo-198338` (flagged in community_review.json and issue #194775) formalized
only the background Corollary 2.3 from lecture notes restricted to `epsilon >= 2 R_m(G)`, omitting
every question actually raised by the source post:
- Question 1: For the singleton class `G = {id}` and real i.i.d. `Z_i in [a, b]`, bound (1)
  `exp(-2 m (eps - 2 R_m(G))^2 / (b - a)^2)` appears tighter than Hoeffding whenever
  `R_m(G) > eps`; does `R_m(G) <= eps` always hold or is (1) genuinely better than Hoeffding?
- Question 2 (Edit): For `S = |(1/m) sum Z_i - E[Z]|`, what can be said about the behavior of
  `E[S]`, and how does the McDiarmid bound `exp(-2 m (eps - E[S])^2 / (b - a)^2)` compare with
  Hoeffding's inequality (which bound should one use)?

This corrected edition resolves both questions completely:
1. **Singleton class `G = {id}` (Question 1a)**: The empirical and expected Rademacher averages of
   any singleton class `{id}` vanish identically (`rademacherAverage mu m (fun _ : Unit => id) = 0`),
   so `R_m({id}) <= eps` holds for every `eps >= 0` and bound (1) collapses identically to
   one-sided Hoeffding's inequality.
2. **General finite class `G` — valid vs invalid regime (Question 1b)**:
   - For every finite nonempty class `G`, `0 <= rademacherAverage mu m g`. Consequently, throughout
     its valid domain `eps >= 2 R_m(G)` (inherited from Corollary 2.3 with `delta in (0, 1]`),
     bound (1) is NEVER tighter than one-sided Hoeffding (`hoeffdingOneSided <= rademacherBound`),
     and is strictly weaker whenever `R_m(G) > 0` and `eps > 0`.
   - In the invalid regime `0 <= eps < R_m(G)` where the squared shift `(eps - 2 R_m)^2 > eps^2`
     creates the appearance of a tighter bound, taking the symmetric two-function class
     `G_pm = {+id, -id}` and uniform `{-1, +1}` random variables on `[-1, 1]` shows that bound (1)
     is algebraically smaller than Hoeffding yet FALSE as a probability bound (for every `m >= 1`
     at `eps = 0`, and for `m = 1` at every `0 < eps < 1 = R_1(G_pm)`).
3. **Behavior of `E[S]` (Question 2a)**:
   - Universal bounds for all `m >= 1`, `a < b`, and i.i.d. `Z_1, ..., Z_m in [a, b]`:
       `0 <= E[S] <= sqrt(Var(Z_1) / m) <= (b - a) / (2 * sqrt m)`.
   - Matching `Omega((b - a) / sqrt m)` lower bound: for every `a < b` and `m >= 1`, uniform
     `{a, b}` i.i.d. random variables achieve `(b - a) / (2 * sqrt (3 * m)) <= E[S]`.
4. **McDiarmid vs Hoeffding — valid bounds and exact crossover (Question 2b)**:
   - Both one-sided and two-sided Hoeffding bounds (for all `eps >= 0`) and McDiarmid's bounded-
     differences bound on `S` (for all `eps >= E[S]`) hold for all i.i.d. `Z_1, ..., Z_m in [a, b]`.
   - Exact crossover deciding which bound to use: for every `m >= 1`, `a < b`, and every
     `0 < ES <= (b - a) / (2 * sqrt m)`, letting
       `eps_crit = ES / 2 + (b - a)^2 * log 2 / (4 * m * ES)`:
     we always have `ES < eps_crit`; McDiarmid STRICTLY beats two-sided Hoeffding on
     `[ES, eps_crit)`, equals it at `eps_crit`, and two-sided Hoeffding STRICTLY beats McDiarmid
     for all `eps > eps_crit` (while one-sided Hoeffding strictly beats McDiarmid for all
     `eps >= ES`, and McDiarmid's formula fails on `0 < eps < ES` for `m = 1` uniform `{a, b}`).

Earlier work:
- MathOverflow 198338 answers (2015-02-25 to 2015-03-01): `Manuel Schmidt` (#198409, 2015-02-25,
  edited 2015-03-03) argued that the bounded-differences derivation for the supremum `S` requires
  `E[S] < eps` (leaving `E[S] >= 0`); `Iosif Pinelis` (#198752, 2015-03-01) showed `E[S] >= 0` by
  swapping `sup` and `E`.
- Upstream parent PRs: batch PR #170315 (`@CydeWeys`, 2026-12-01, merged 2026-12-01) landed both
  `statements/mo-198338.lean` (background Corollary 2.3 for `eps >= 2 R_m(G)`) and its credited
  proof (superseding closed unmerged PRs #121763 and #121790 by `@CydeWeys`, 2026-11-29). In
  particular, `@CydeWeys`'s parent proof in PR #121790 (2026-11-29, landed in #170315) already
  formalized the Lean lemma `hasSubgaussianMGF_bounded_diff` establishing McDiarmid's bounded-
  differences inequality, which this corrected edition reproves and applies to the supremum `S`.
  Batch PR #172990 (`@hafidh561`, created 2026-12-01, merged 2026-12-13) only replaced
  `proofs/mo-198338.lean` with a shorter proof.
- Google DeepMind's library github.com/google-deepmind/formal-papers (commit 73c76b4ba558,
  2026-12-04), PaperLib/Probability/EmpiricalProcess/RademacherGeneralization.lean, proves
  general tail bounds with Rademacher averages in Lean, for example
  `measureReal_population_sub_empiricalRademacherComplexity_ge_le` (a bounded-differences tail
  bound for the gap between the population and the empirical Rademacher complexity). The singleton
  and two-function classes, the bounds on `E[S]` and the comparisons with Hoeffding's inequality
  are not stated there.
- Review issue #194775 (`@LordMike`, 2026-12-05, confirmed by `@jswiergo`, `@jwiedeman`, and
  `@CydeWeys`) contained prose review discussion only and no Lean proof of the comparisons or
  `E[S]` analysis.
-/

namespace OMA.S_mo_198338_c2

open MeasureTheory ProbabilityTheory

/-- Empirical Rademacher average of a finite nonempty function class `g : ι → α → ℝ` on `z`. -/
noncomputable def rademacherEmpirical {α ι : Type} [Fintype ι] [Nonempty ι]
    (m : ℕ) (g : ι → α → ℝ) (z : Fin m → α) : ℝ :=
  ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
    Finset.univ.sup' Finset.univ_nonempty fun j : ι =>
      (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (z i)

/-- Expected Rademacher average of `g` under the `m`-fold i.i.d. product law `μ^m`. -/
noncomputable def rademacherAverage {α ι : Type} [MeasurableSpace α]
    [Fintype ι] [Nonempty ι] (μ : Measure α) (m : ℕ) (g : ι → α → ℝ) : ℝ :=
  ∫ z : Fin m → α, rademacherEmpirical m g z ∂Measure.pi (fun _ => μ)

/-- One-sided Hoeffding tail bound `exp(-2 m eps^2 / (b - a)^2)`. -/
noncomputable def hoeffdingOneSided (m : ℕ) (a b ε : ℝ) : ℝ :=
  Real.exp (-(2 * (m : ℝ) * ε ^ 2) / (b - a) ^ 2)

/-- Two-sided Hoeffding tail bound `2 exp(-2 m eps^2 / (b - a)^2)`. -/
noncomputable def hoeffdingTwoSided (m : ℕ) (a b ε : ℝ) : ℝ :=
  2 * Real.exp (-(2 * (m : ℝ) * ε ^ 2) / (b - a) ^ 2)

/-- Formula (1) from the source post: `exp(-2 m (eps - 2 R)^2 / (b - a)^2)`. -/
noncomputable def rademacherBound (m : ℕ) (a b R ε : ℝ) : ℝ :=
  Real.exp (-(2 * (m : ℝ) * (ε - 2 * R) ^ 2) / (b - a) ^ 2)

/-- McDiarmid tail bound on `S`: `exp(-2 m (eps - ES)^2 / (b - a)^2)`. -/
noncomputable def mcdiarmidBound (m : ℕ) (a b ES ε : ℝ) : ℝ :=
  Real.exp (-(2 * (m : ℝ) * (ε - ES) ^ 2) / (b - a) ^ 2)

/-- Empirical mean deviation `S(ω) = |(1/m) ∑ Z_i(ω) - E[Z]|`. -/
noncomputable def absDev {Ω : Type} (m : ℕ) (Z : Fin m → Ω → ℝ) (μ : Measure ℝ) (ω : Ω) : ℝ :=
  |(m : ℝ)⁻¹ * (∑ i : Fin m, Z i ω) - ∫ x : ℝ, x ∂μ|

/-- Expected deviation `E[S]` of the sample mean from the true mean. -/
noncomputable def expectedAbsDev {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (m : ℕ)
    (Z : Fin m → Ω → ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ ω, absDev m Z μ ω ∂P

/-- Symmetric two-function class `G_pm = {+id, -id}` on `ℝ`. -/
def symIdClass : Bool → ℝ → ℝ
  | true, x => x
  | false, x => -x

/-- Complete resolution of MathOverflow 198338 (Questions 1 and 2):
(1) For `G = {id}`, `R_m({id}) = 0` identically, so `R_m <= eps` for all `eps >= 0` and (1) equals
    one-sided Hoeffding.
(2) For every bounded finite nonempty class `G`, `0 <= R_m(G)` and on the valid domain
    `eps >= 2 R_m(G)`, bound (1) never improves on one-sided Hoeffding; in the invalid domain
    `0 <= eps < R_m(G)`, `G_pm = {+id, -id}` with uniform `{-1, +1}` RVs shows (1) is smaller than
    Hoeffding yet strictly violated as a tail bound.
(3) Behavior of `E[S]`: universal bounds `0 <= E[S] <= sqrt(Var(Z_1)/m) <= (b - a)/(2 sqrt m)` for
    all i.i.d. `Z_i in [a, b]`, and matching lower bound `(b - a)/(2 sqrt(3 m)) <= E[S]` for
    uniform `{a, b}` RVs.
(4) Valid one-sided Hoeffding, two-sided Hoeffding, and McDiarmid bounds on `S`, together with the
    exact crossover threshold `eps_crit` characterizing when McDiarmid vs two-sided Hoeffding is
    tighter, plus failure of McDiarmid's formula for `0 < eps < E[S]`. -/
theorem main :
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) (m : ℕ),
      a < b → 0 < m → (∀ᵐ x ∂μ, x ∈ Set.Icc a b) →
      rademacherAverage μ m (fun (_ : Unit) (x : ℝ) => x) = 0 ∧
      ∀ ε : ℝ, 0 ≤ ε →
        rademacherAverage μ m (fun (_ : Unit) (x : ℝ) => x) ≤ ε ∧
        rademacherBound m a b (rademacherAverage μ m (fun (_ : Unit) (x : ℝ) => x)) ε =
          hoeffdingOneSided m a b ε) ∧
    (∀ (α ι : Type) [MeasurableSpace α] [Fintype ι] [Nonempty ι]
      (μ : Measure α) [IsProbabilityMeasure μ] (m : ℕ) (g : ι → α → ℝ) (a b : ℝ),
      0 < m → a < b → (∀ j, Measurable (g j) ∧ ∀ x, g j x ∈ Set.Icc a b) →
      0 ≤ rademacherAverage μ m g ∧
      (∀ ε : ℝ, 2 * rademacherAverage μ m g ≤ ε →
        hoeffdingOneSided m a b ε ≤ rademacherBound m a b (rademacherAverage μ m g) ε ∧
        (0 < rademacherAverage μ m g → 0 < ε →
          hoeffdingOneSided m a b ε < rademacherBound m a b (rademacherAverage μ m g) ε))) ∧
    (∀ (m : ℕ), 0 < m →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (Z : Fin m → Ω → ℝ),
        (∀ i, Measurable (Z i)) ∧ iIndepFun Z P ∧ (∀ i, Measure.map (Z i) P = μ) ∧
        (∀ i ω, Z i ω ∈ Set.Icc (-1 : ℝ) 1) ∧
        0 < rademacherAverage μ m symIdClass ∧
        (∀ ε : ℝ, 0 ≤ ε → ε < rademacherAverage μ m symIdClass →
          rademacherBound m (-1) 1 (rademacherAverage μ m symIdClass) ε <
            hoeffdingOneSided m (-1) 1 ε) ∧
        rademacherBound m (-1) 1 (rademacherAverage μ m symIdClass) 0 <
          P.real {ω | (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Bool =>
            (∫ x, symIdClass j x ∂μ) - (m : ℝ)⁻¹ * ∑ i : Fin m, symIdClass j (Z i ω))} ∧
        (m = 1 → rademacherAverage μ m symIdClass = 1 ∧
          ∀ ε : ℝ, 0 < ε → ε < 1 →
            rademacherBound m (-1) 1 (rademacherAverage μ m symIdClass) ε <
              P.real {ω | ε ≤ absDev m Z μ ω})) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (hm : 0 < m)
      (Z : Fin m → Ω → ℝ) (a b : ℝ),
      a < b → (∀ i, Measurable (Z i)) → iIndepFun Z P →
      (∀ i, Measure.map (Z i) P = μ) → (∀ i ω, Z i ω ∈ Set.Icc a b) →
      0 ≤ expectedAbsDev P m Z μ ∧
      expectedAbsDev P m Z μ ≤ Real.sqrt (variance (Z ⟨0, hm⟩) P / (m : ℝ)) ∧
      expectedAbsDev P m Z μ ≤ (b - a) / (2 * Real.sqrt (m : ℝ)) ∧
      (∀ ε : ℝ, 0 ≤ ε →
        P.real {ω | ε ≤ (∫ x : ℝ, x ∂μ) - (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω} ≤
          hoeffdingOneSided m a b ε ∧
        P.real {ω | ε ≤ absDev m Z μ ω} ≤ hoeffdingTwoSided m a b ε) ∧
      (∀ ε : ℝ, expectedAbsDev P m Z μ ≤ ε →
        P.real {ω | ε ≤ absDev m Z μ ω} ≤
          mcdiarmidBound m a b (expectedAbsDev P m Z μ) ε)) ∧
    (∀ (a b : ℝ) (m : ℕ), a < b → 0 < m →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (Z : Fin m → Ω → ℝ),
        (∀ i, Measurable (Z i)) ∧ iIndepFun Z P ∧ (∀ i, Measure.map (Z i) P = μ) ∧
        (∀ i ω, Z i ω ∈ Set.Icc a b) ∧
        (b - a) / (2 * Real.sqrt (3 * (m : ℝ))) ≤ expectedAbsDev P m Z μ ∧
        (m = 1 → expectedAbsDev P m Z μ = (b - a) / 2 ∧
          ∀ ε : ℝ, 0 < ε → ε < (b - a) / 2 →
            mcdiarmidBound m a b (expectedAbsDev P m Z μ) ε <
              P.real {ω | ε ≤ absDev m Z μ ω})) ∧
    (∀ (m : ℕ) (a b ES : ℝ), 0 < m → a < b →
      0 < ES → ES ≤ (b - a) / (2 * Real.sqrt (m : ℝ)) →
      let ε_crit := ES / 2 + (b - a) ^ 2 * Real.log 2 / (4 * (m : ℝ) * ES)
      ES < ε_crit ∧
      (∀ ε : ℝ, ES ≤ ε → ε < ε_crit →
        mcdiarmidBound m a b ES ε < hoeffdingTwoSided m a b ε) ∧
      mcdiarmidBound m a b ES ε_crit = hoeffdingTwoSided m a b ε_crit ∧
      (∀ ε : ℝ, ε_crit < ε →
        hoeffdingTwoSided m a b ε < mcdiarmidBound m a b ES ε) ∧
      (∀ ε : ℝ, ES ≤ ε →
        hoeffdingOneSided m a b ε < mcdiarmidBound m a b ES ε)) := by
  sorry

end OMA.S_mo_198338_c2
