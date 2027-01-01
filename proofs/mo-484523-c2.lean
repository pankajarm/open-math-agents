import OMAStatements.S_mo_484523_c2
import Mathlib

/-! The line through the three points meets the curve in the roots of Mathlib's `addPolynomial`; evaluating at the zero of the line gives the cube. -/

namespace ThreeDescent
open WeierstrassCurve.Affine Polynomial OMA.S_mo_484523_c2

variable {K : Type} [Field K] [DecidableEq K] {a b : K}

lemma eq_iff (x y : K) : (W3 a b).Equation x y ↔ y ^ 2 + a * x * y + b * y = x ^ 3 := by
  rw [equation_iff]; simp [W3]

lemma negY_eq (x y : K) : (W3 a b).negY x y = -y - a * x - b := by simp [negY, W3]

lemma neg_cube (x y : K) (h : (W3 a b).Equation x y) : y * (W3 a b).negY x y = (-x) ^ 3 := by
  rw [eq_iff] at h; rw [negY_eq]; linear_combination -h

lemma one (P : (W3 a b).Point) : IsCube (yc P * yc (-P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨1, by simp [yc]; rfl⟩
  · exact ⟨-x, neg_cube x y h.1⟩

lemma line {x₁ x₂ y₁ y₂ : K} (h₁ : (W3 a b).Equation x₁ y₁) (h₂ : (W3 a b).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (W3 a b).negY x₂ y₂)) :
    IsCube (y₁ * y₂ * (W3 a b).negAddY x₁ x₂ y₁ ((W3 a b).slope x₁ x₂ y₁ y₂)) := by
  have hy2 : y₂ = (W3 a b).slope x₁ x₂ y₁ y₂ * (x₂ - x₁) + y₁ := by
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ (W3 a b).negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have := Y_eq_of_Y_ne h₁ h₂ hx hy
      rw [hx, sub_self, mul_zero, zero_add, this]
    · rw [slope_of_X_ne hx]
      have : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
      field_simp; ring
  have hp := addPolynomial_slope h₁ h₂ hxy
  rw [addPolynomial_eq] at hp
  have e : (W3 a b).negAddY x₁ x₂ y₁ ((W3 a b).slope x₁ x₂ y₁ y₂) =
      (W3 a b).slope x₁ x₂ y₁ y₂ * ((W3 a b).slope x₁ x₂ y₁ y₂ ^ 2 + a * (W3 a b).slope x₁ x₂ y₁ y₂ - x₁ - x₂ - x₁) + y₁ := by
    simp [W3]
  generalize (W3 a b).slope x₁ x₂ y₁ y₂ = ℓ at hp hy2 e ⊢
  rw [e, hy2]
  have hev : ∀ t : K, t ^ 3 - (ℓ * (t - x₁) + y₁) ^ 2 - a * t * (ℓ * (t - x₁) + y₁) - b * (ℓ * (t - x₁) + y₁) =
      (t - x₁) * (t - x₂) * (t - (ℓ ^ 2 + a * ℓ - x₁ - x₂)) := fun t => by
    have := congrArg (Polynomial.eval t) hp
    simp [Cubic.toPoly, W3] at this
    linear_combination (-1 : K) * this
  by_cases h0 : ℓ = 0
  · refine ⟨y₁, ?_⟩
    rw [h0]; ring
  · obtain ⟨t₀, ht⟩ : ∃ t : K, t = x₁ - y₁ / ℓ := ⟨_, rfl⟩
    have hL : ℓ * (t₀ - x₁) + y₁ = 0 := by rw [ht]; field_simp; ring
    have e1 : y₁ = ℓ * (x₁ - t₀) := by rw [ht]; field_simp; ring
    have h3 := hev t₀
    rw [hL] at h3
    refine ⟨-ℓ * t₀, ?_⟩
    rw [e1]
    linear_combination (ℓ ^ 3) * h3

lemma two (P Q : (W3 a b).Point) : IsCube (yc P * yc Q * yc (-(P + Q))) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · obtain ⟨u, hu⟩ := one Q
    refine ⟨u, ?_⟩
    rw [show (Point.zero : (W3 a b).Point) = 0 from rfl, zero_add]; simpa [yc] using hu
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · obtain ⟨u, hu⟩ := one (Point.some x₁ y₁ h₁)
    refine ⟨u, ?_⟩
    rw [show (Point.zero : (W3 a b).Point) = 0 from rfl, add_zero]; simpa [yc] using hu
  by_cases hxy : x₁ = x₂ ∧ y₁ = (W3 a b).negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    obtain ⟨hx, hy⟩ := hxy
    refine ⟨-x₂, ?_⟩
    change y₁ * y₂ * 1 = _
    rw [hy, mul_one, mul_comm]; exact neg_cube x₂ y₂ h₂.1
  · rw [Point.add_some hxy, Point.neg_some]
    change IsCube (y₁ * y₂ * (W3 a b).negY _ ((W3 a b).addY _ _ _ _))
    rw [addY, negY_negY]
    exact line h₁.1 h₂.1 hxy

lemma three (P Q : (W3 a b).Point) (hP : yc P ≠ 0) (hQ : yc Q ≠ 0) (hR : yc (-(P + Q)) ≠ 0) :
    IsCube (yc (P + Q) / (yc P * yc Q)) := by
  obtain ⟨u, hu⟩ := one (P + Q)
  obtain ⟨v, hv⟩ := two P Q
  have hv0 : v ≠ 0 := by
    rintro rfl; rw [zero_pow (by norm_num)] at hv
    exact mul_ne_zero (mul_ne_zero hP hQ) hR hv
  refine ⟨u / v, ?_⟩
  rw [div_pow, ← hu, ← hv]
  field_simp

lemma four (Q : (W3 a b).Point) (h1 : yc Q ≠ 0) (h2 : yc (2 • Q) ≠ 0) (h3 : yc (-(2 • Q)) ≠ 0)
    (h4 : yc (-(3 • Q)) ≠ 0) : IsCube (yc (3 • Q)) := by
  have e2 : 2 • Q = Q + Q := two_nsmul Q
  have e3 : 3 • Q = Q + 2 • Q := by rw [succ_nsmul', add_comm]
  obtain ⟨u, hu⟩ := three Q Q h1 h1 (by rw [← e2]; exact h3)
  obtain ⟨v, hv⟩ := three Q (2 • Q) h1 h2 (by rw [← e3]; exact h4)
  rw [← e2] at hu
  rw [← e3] at hv
  refine ⟨v * u * yc Q, ?_⟩
  rw [div_eq_iff (mul_ne_zero h1 h2)] at hv
  rw [div_eq_iff (mul_ne_zero h1 h1)] at hu
  rw [hv, hu]; ring

lemma five (hb : b ≠ 0) : ∃ h : (W3 a b).Nonsingular 0 0, Point.some 0 0 h + Point.some 0 0 h = -Point.some 0 0 h := by
  have h : (W3 a b).Nonsingular 0 0 := by
    rw [nonsingular_iff']
    refine ⟨by simp [W3], Or.inr ?_⟩
    simpa [W3] using hb
  refine ⟨h, ?_⟩
  have hy : (0 : K) ≠ (W3 a b).negY 0 0 := by
    intro h; apply hb; rw [negY_eq] at h; linear_combination h
  rw [Point.add_self_of_Y_ne hy, Point.neg_some]
  have hs : (W3 a b).slope 0 0 0 0 = 0 := by
    rw [slope_of_Y_ne rfl hy]; simp [W3]
  simp only [Point.some.injEq, addY, negAddY, addX, hs]
  simp [W3]

end ThreeDescent

theorem OMA.solution : type_of% @OMA.S_mo_484523_c2.main :=
  fun _ _ _ _ _ => ⟨ThreeDescent.one, ThreeDescent.two, ThreeDescent.three, ThreeDescent.four, fun hb => ThreeDescent.five hb⟩
