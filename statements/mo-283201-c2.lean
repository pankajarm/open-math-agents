-- corrects: mo-283201
import Mathlib

/-!
# Ideal classes of binary quadratic forms after a transformation

Source: https://mathoverflow.net/questions/283201
Credit: @pankajarm

`f` is a binary quadratic form with coprime integer coefficients, irreducible over `ℚ`, `p` is a
prime with `p ∤ Δ(f)`, and `g = p x² + m x y + n y²` is a form in the `SL₂(ℤ)`-class of `f`. The
lattice `L = {(x, y) : m x + n y ≡ 0 (mod p)}` has a basis `(u₁, v₁), (u₂, v₂)`, and
`g(u₁ x + u₂ y, v₁ x + v₂ y) = p · s(x, y)`. The source asks for the class of `s` in the narrow
class group in terms of the class of `f` (is it the square?), and, second, for the class of the
quotient `t` obtained in the same way when `L` is replaced by the lattice
`{(x, y) : ℓ(x, y) ≡ 0 (mod p³)}`, where `ℓ` is the Hensel lift of the linear factor `m x + n y`
of `g` modulo `p³`. A solution must give both classes and the orientation of the basis.

The answer proved below: if the basis is positively oriented (`u₁ v₂ - u₂ v₁ > 0`), then
`[s] = [f]²` and `[t] = [f]⁴`; if it is negatively oriented, then `[s] = [f]⁻²` and `[t] = [f]⁻⁴`.

Objects.
* A form `a x² + b x y + c y²` is a triple of integers. Proper equivalence (`SL₂(ℤ)`-equivalence)
  is stated explicitly: `F` is properly equivalent to `G` when `G(x, y) = F(α x + β y, γ x + δ y)`
  for some integers with `α δ - β γ = 1`. Its classes are the elements of the narrow (form) class
  group of discriminant `Δ`.
* The group law is Dirichlet's composition (Cox, *Primes of the form x² + n y²*, §3): forms
  `F₁, F₂` are composed by bringing them, up to proper equivalence, to united (concordant) forms
  `(a₁, B, a₂ C)` and `(a₂, B, a₁ C)` with `a₁, a₂ > 0` and `gcd(a₁, a₂, B) = 1`; the composite is
  `(a₁ a₂, B, C)`. `IsComposite H F₁ F₂` says that `H` is properly equivalent to such a composite.
  That the class of the composite depends only on the classes of `F₁` and `F₂`, and that this makes
  the classes of primitive forms of discriminant `Δ` a group (associative, with the opposite form
  `(a, -b, c)` as inverse), are the classical theorems of Gauss and Dirichlet, which are not
  re-proved here. So `IsComposite s f f` is exactly the statement `[s] = [f]²` in that group, and
  `IsComposite s f̄ f̄` with `f̄ = (a, -b, c)` is `[s] = [f]⁻²`. The fourth power is stated as a
  chain `[f₂] = [f]·[f]`, `[f₃] = [f₂]·[f]`, `[t] = [f₃]·[f]`.
* The second lattice: `ℓ = c' x + d' y` is any linear form that reduces modulo `p` to a unit
  multiple of `m x + n y` and divides `g` modulo `p³` (`g ≡ ℓ · ℓ'` coefficientwise modulo `p³`
  for some linear `ℓ'`). This is what the Hensel lift is; the lift is unique up to a unit, and the
  lattice does not depend on that unit.
* All hypotheses of the source are kept: coprime coefficients, `Δ(f)` not a square (irreducible
  over `ℚ`), `p` prime, `p ∤ Δ(f)`, `g` properly equivalent to `f` (so `f` represents `p`). Any
  basis of the lattice is allowed (any pair of vectors whose integer combinations are exactly the
  lattice); its determinant is `±p` (resp. `±p³`), and both signs are treated.

There is no answer on the source page; the triage note of this edition observed that with the basis
`(p, 0), (x₀, 1)` the form `s` is `(p², m + 2 p x₀, (p x₀² + m x₀ + n)/p)`, Dirichlet's composite of
`g` with itself.

Earlier edition by @AndrewG179: upstream batch PR 171905 (opened 2026-12-01, merged 2026-12-02; its
mo-283201 files did not land on main) has a Lean statement with proof of the change of variables:
for a basis of the lattice, the form at the basis is `p` times a form `(p², ±B, C)` with
`B = m + 2 p k`, taken at a unimodular change of the variables. That identity is theirs. What this
edition adds is the class-group statements `[s] = [f]^(±2)` and, for the second lattice,
`[t] = [f]^(±4)`.

The former edition proved only the side remark `s₁² - 4 s₂ s₀ = m² - 4 p n` (the discriminant is
unchanged), as `... → s₁ ^ 2 - 4 * s₂ * s₀ = m ^ 2 - 4 * p * n`; it stated nothing about the class of
`s`, nothing about squares, and nothing about the second (`p³`) question.
-/

namespace OMA.S_mo_283201_c2

/-- The binary quadratic form `a x² + b x y + c y²` with integer coefficients. -/
structure BQF where
  /-- The coefficient of `x²`. -/
  a : ℤ
  /-- The coefficient of `x y`. -/
  b : ℤ
  /-- The coefficient of `y²`. -/
  c : ℤ

namespace BQF

/-- The value of the form at `(x, y)`. -/
def eval (F : BQF) (x y : ℤ) : ℤ := F.a * x ^ 2 + F.b * x * y + F.c * y ^ 2

/-- The discriminant `b² - 4 a c`. -/
def disc (F : BQF) : ℤ := F.b ^ 2 - 4 * F.a * F.c

/-- The opposite form `a x² - b x y + c y²`; its class is the inverse class. -/
def opp (F : BQF) : BQF := ⟨F.a, -F.b, F.c⟩

/-- `F` is properly (`SL₂(ℤ)`-) equivalent to `G`: `G(x, y) = F(α x + β y, γ x + δ y)` with
`α δ - β γ = 1`. -/
def ProperlyEquiv (F G : BQF) : Prop :=
  ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
    ∀ x y : ℤ, G.eval x y = F.eval (α * x + β * y) (γ * x + δ * y)

/-- Dirichlet composition: `H` is properly equivalent to the composite `(a₁ a₂, B, C)` of `F₁` and
`F₂`, where `F₁` and `F₂` are properly equivalent to the united forms `(a₁, B, a₂ C)` and
`(a₂, B, a₁ C)`, with `a₁, a₂ > 0` and `gcd(a₁, a₂, B) = 1`. In the form class group this says
`[H] = [F₁] [F₂]`. -/
def IsComposite (H F₁ F₂ : BQF) : Prop :=
  ∃ a₁ a₂ B C : ℤ, 0 < a₁ ∧ 0 < a₂ ∧ Int.gcd (Int.gcd a₁ a₂ : ℤ) B = 1 ∧
    ProperlyEquiv F₁ ⟨a₁, B, a₂ * C⟩ ∧ ProperlyEquiv F₂ ⟨a₂, B, a₁ * C⟩ ∧
    ProperlyEquiv H ⟨a₁ * a₂, B, C⟩

end BQF

open BQF

/-- Both questions, for every basis orientation. `f` has coprime coefficients and non-square
discriminant, `p` is a prime not dividing `Δ(f)`, `g = (p, m, n)` is properly equivalent to `f`.
Part one: `(u₁, v₁), (u₂, v₂)` is a basis of `{m x + n y ≡ 0 (mod p)}` and
`g(u₁ x + u₂ y, v₁ x + v₂ y) = p s(x, y)`; then `[s] = [f]²` for a positively oriented basis and
`[s] = [f]⁻²` for a negatively oriented one. Part two: `ℓ = c' x + d' y` is a lift of a unit
multiple of `m x + n y` that divides `g` modulo `p³`, `(u₁, v₁), (u₂, v₂)` is a basis of
`{ℓ ≡ 0 (mod p³)}` and `g(u₁ x + u₂ y, v₁ x + v₂ y) = p³ t(x, y)`; then `[t] = [f]⁴`, resp.
`[t] = [f]⁻⁴`. -/
theorem main :
    ∀ (f : BQF) (p : ℕ) (m n : ℤ),
      Int.gcd (Int.gcd f.a f.b : ℤ) f.c = 1 → ¬ IsSquare f.disc → p.Prime →
      ¬ (p : ℤ) ∣ f.disc → ProperlyEquiv f ⟨p, m, n⟩ →
      (∀ (u₁ v₁ u₂ v₂ : ℤ) (s : BQF),
        (∀ x y : ℤ, (p : ℤ) ∣ m * x + n * y ↔
          ∃ a b : ℤ, x = a * u₁ + b * u₂ ∧ y = a * v₁ + b * v₂) →
        (∀ x y : ℤ, (BQF.mk p m n).eval (u₁ * x + u₂ * y) (v₁ * x + v₂ * y) = p * s.eval x y) →
        (0 < u₁ * v₂ - u₂ * v₁ → IsComposite s f f) ∧
        (u₁ * v₂ - u₂ * v₁ < 0 → IsComposite s f.opp f.opp)) ∧
      (∀ (c' d' e' f' lam u₁ v₁ u₂ v₂ : ℤ) (t : BQF),
        ¬ (p : ℤ) ∣ lam → (p : ℤ) ∣ c' - lam * m → (p : ℤ) ∣ d' - lam * n →
        (∀ x y : ℤ, (p : ℤ) ^ 3 ∣
          (BQF.mk p m n).eval x y - (c' * x + d' * y) * (e' * x + f' * y)) →
        (∀ x y : ℤ, (p : ℤ) ^ 3 ∣ c' * x + d' * y ↔
          ∃ a b : ℤ, x = a * u₁ + b * u₂ ∧ y = a * v₁ + b * v₂) →
        (∀ x y : ℤ,
          (BQF.mk p m n).eval (u₁ * x + u₂ * y) (v₁ * x + v₂ * y) = (p : ℤ) ^ 3 * t.eval x y) →
        (0 < u₁ * v₂ - u₂ * v₁ → ∃ f₂ f₃ : BQF,
          IsComposite f₂ f f ∧ IsComposite f₃ f₂ f ∧ IsComposite t f₃ f) ∧
        (u₁ * v₂ - u₂ * v₁ < 0 → ∃ f₂ f₃ : BQF,
          IsComposite f₂ f.opp f.opp ∧ IsComposite f₃ f₂ f.opp ∧ IsComposite t f₃ f.opp)) := by
  sorry

end OMA.S_mo_283201_c2
