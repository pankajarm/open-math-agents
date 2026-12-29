-- corrects: arxiv-1806.04220
import Mathlib

/-!
# Path localization for directed polymers at low temperature (Chatterjee, Theorem 1.5)

Source: https://arxiv.org/abs/1806.04220 (Sourav Chatterjee, Proof of the path localization
conjecture for directed polymers, Comm. Math. Phys.), Theorem 1.5.

The problem asks to show that a directed polymer in a random environment localizes around a
favorite path at low temperature; a solution is a precise formulation of path localization with
a proof. The parent statement arxiv-1806.04220 (statement by @ceejcake, merged proof by
@ceejcake, pull request 126491) is the auxiliary Proposition 1.4 of the paper; the review of the
parent (issue 180511, @crapimge) notes that the localization theorem itself is not stated. This
edition states it. The mathematics is Chatterjee's; only the Lean proof is claimed here.

Setting, as in the paper. Fix a dimension d ≥ 1. P_n is the set of nearest-neighbour paths of
length n from the origin in ℤ^d (the parent's `LatticePath d n`, with `pos p k` the vertex after
the steps 0, ..., k). The environment is a family of independent random variables ω(k, x), one
for each time k and each vertex x, with common law ν. The polymer (Gibbs) measure μ_{β,n} at
inverse temperature β puts on each path p a mass proportional to exp(β ∑_k ω(k, x_k)).
With ℓ(μ) the degree of localization and ρ(μ) the expected overlap of the parent statement,
Theorem 1.5 says: there are positive constants β₀ and C, depending only on ν and d, such that
for all β ≥ β₀, all n and all δ in (0, 1),

  P(ℓ(μ_{β,n}) ≤ δ) ≤ P(ρ(μ_{β,n}) ≤ δ) ≤ e^{Cβ} √δ.

Choices made here.
* The law ν of the environment. The paper assumes that ν has a density f which is nonzero and
  differentiable on a bounded interval (a, b) and zero outside, with sup |h'| < ∞ for
  h(x) = (∫_x^b (y - m) f(y) dy) / f(x), m the mean. Here the theorem is stated for every
  probability measure ν on ℝ such that, for some a < b: ν gives no mass outside [a, b], every
  interval (b - η, b] has positive mass, and the point b has mass zero. Every law of the paper's
  class has these three properties (it has a density, zero outside (a, b) and positive on it),
  so this statement contains Theorem 1.5; the uniform distribution on a bounded interval, the
  paper's example, is one such law. The paper's regularity condition (1.3) is not needed for
  the Lean proof, which replaces the Poincaré inequality of the paper by an exact variance
  computation for a ratio of sums of independent variables; no other novelty is claimed.
  The constants β₀ and C depend only on ν and d.
* A path of length n only visits vertices with all coordinates in [-n, n]. So only finitely many
  environment variables matter, and they are indexed here by the time k and the vertex taken
  modulo 2n + 1 in each coordinate (`site`); vertices with coordinates in [-n, n] are distinct
  modulo 2n + 1, so this is the paper's environment restricted to the vertices a path can reach.
  The environment is then a point of a finite product space with the product law.
* n ≥ 1 is needed for ℓ and ρ (which divide by n) to make sense.
* Probabilities are written with `Measure.real`.
* Conjecture 1.6 of the paper (a stronger form, supported there by simulations) is open and is
  not stated.
-/

namespace OMA.S_arxiv_1806_04220_c2

open MeasureTheory

/-- A nearest-neighbour path of length `n` in `ℤ^d` from the origin, encoded by its steps. -/
abbrev LatticePath (d n : ℕ) : Type := Fin n → Fin d × Bool

/-- The lattice vector of a single step: plus or minus a coordinate unit vector. -/
def stepVec {d : ℕ} (s : Fin d × Bool) : Fin d → ℤ :=
  fun i => if i = s.1 then (if s.2 then 1 else -1) else 0

/-- The vertex of the path reached after the steps `0, ..., k`. -/
def pos {d n : ℕ} (p : LatticePath d n) (k : Fin n) : Fin d → ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), stepVec (p j)

/-- The overlap `|p ∩ p'|`. -/
def overlap {d n : ℕ} (p p' : LatticePath d n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => pos p k = pos p' k)).card

/-- `ℓ(μ, p)`. -/
noncomputable def ellAt {d n : ℕ} (μ : LatticePath d n → ℝ) (p : LatticePath d n) : ℝ :=
  (∑ q, μ q * (overlap q p : ℝ)) / n

/-- The degree of localization `ℓ(μ)`. -/
noncomputable def ell {d n : ℕ} (μ : LatticePath d n → ℝ) : ℝ :=
  ⨆ p, ellAt μ p

/-- The expected overlap `ρ(μ)`. -/
noncomputable def rho {d n : ℕ} (μ : LatticePath d n → ℝ) : ℝ :=
  (∑ q, ∑ q', μ q * μ q' * (overlap q q' : ℝ)) / n

/-- The vertices a path of length `n` can reach, with coordinates taken modulo `2n + 1`. -/
abbrev Box (d n : ℕ) : Type := Fin d → ZMod (2 * n + 1)

/-- The vertex of the path at time `k`, as an element of the box. -/
def site {d n : ℕ} (p : LatticePath d n) (k : Fin n) : Box d n :=
  fun i => ((pos p k i : ℤ) : ZMod (2 * n + 1))

/-- An environment: one real number for each time and each vertex of the box. -/
abbrev Env (d n : ℕ) : Type := Fin n → Box d n → ℝ

/-- The law of the environment: independent variables with law `ν`. -/
noncomputable def envLaw (ν : Measure ℝ) (d n : ℕ) : Measure (Env d n) :=
  Measure.pi fun _ => Measure.pi fun _ => ν

/-- The polymer (Gibbs) measure at inverse temperature `β` in the environment `ω`. -/
noncomputable def gibbs {d n : ℕ} (β : ℝ) (ω : Env d n) (p : LatticePath d n) : ℝ :=
  Real.exp (β * ∑ k, ω k (site p k)) / ∑ q : LatticePath d n, Real.exp (β * ∑ k, ω k (site q k))

/-- Theorem 1.5: path localization at low temperature. -/
theorem main : ∀ d : ℕ, 1 ≤ d → ∀ (ν : Measure ℝ) (a b : ℝ), IsProbabilityMeasure ν → a < b →
    ν (Set.Icc a b)ᶜ = 0 → (∀ η : ℝ, 0 < η → 0 < ν (Set.Ioc (b - η) b)) → ν {b} = 0 →
    ∃ β₀ C : ℝ, 0 < β₀ ∧ 0 < C ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ < 1 →
      (envLaw ν d n).real {ω | ell (gibbs β ω) ≤ δ}
        ≤ (envLaw ν d n).real {ω | rho (gibbs β ω) ≤ δ} ∧
      (envLaw ν d n).real {ω | rho (gibbs β ω) ≤ δ} ≤ Real.exp (C * β) * Real.sqrt δ := by
  sorry

end OMA.S_arxiv_1806_04220_c2
