import OMAStatements.S_arxiv_1908_10910_c2
import Mathlib

namespace UniAux

section algebra
variable {A : Type} [CommRing A] [Algebra ℝ A] (d0 d1 : Derivation ℝ A A)

/-- Hamiltonian vector field of `E` -/
def X (E : A) : Derivation ℝ A A := (-(d1 E)) • d0 + (d0 E) • d1

lemma X_apply (E f : A) : X d0 d1 E f = -(d1 E) * d0 f + d0 E * d1 f := by
  simp [X]

lemma der_two (δ : Derivation ℝ A A) : δ 2 = 0 := by exact_mod_cast δ.map_natCast 2

structure Data (y0 y1 E κ a0 a1 : A) : Prop where
  comm : ∀ f, d0 (d1 f) = d1 (d0 f)
  y00 : d0 y0 = 1
  y01 : d1 y0 = 0
  y10 : d0 y1 = 0
  y11 : d1 y1 = 1
  a00 : d0 a0 = 0
  a01 : d1 a0 = 0
  a10 : d0 a1 = 0
  a11 : d1 a1 = 0
  euler : y0 * d0 E + y1 * d1 E = 2 * E
  inv : (d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) * κ = 1

variable {d0 d1} {y0 y1 E κ a0 a1 : A}

lemma two_cancel {a b : A} (h : 2 * a = 2 * b) : a = b := by
  have : (algebraMap ℝ A 2⁻¹) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]; norm_num
  calc a = (algebraMap ℝ A 2⁻¹ * 2) * a := by rw [this, one_mul]
    _ = (algebraMap ℝ A 2⁻¹ * 2) * b := by rw [mul_assoc, h, mul_assoc]
    _ = b := by rw [this, one_mul]

namespace Data
variable (D : Data d0 d1 y0 y1 E κ a0 a1)
include D

lemma e0 : d0 E = y0 * d0 (d0 E) + y1 * d1 (d0 E) := by
  have := congrArg d0 D.euler
  simp only [map_add, Derivation.leibniz, smul_eq_mul, D.y00, D.y10, D.comm, der_two] at this
  linear_combination -this

lemma e1 : d1 E = y0 * d1 (d0 E) + y1 * d1 (d1 E) := by
  have := congrArg d1 D.euler
  simp only [map_add, Derivation.leibniz, smul_eq_mul, D.y01, D.y11, der_two] at this
  linear_combination -this

lemma XE0 : X d0 d1 E (d0 E) = -((d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) * y1) := by
  rw [X_apply]
  linear_combination (-d0 (d0 E)) * D.e1 + d1 (d0 E) * D.e0

lemma XE1 : X d0 d1 E (d1 E) = (d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) * y0 := by
  rw [X_apply, D.comm]
  linear_combination (-d1 (d0 E)) * D.e1 + d1 (d1 E) * D.e0

/-- third derivative of a 2-homogeneous function along the field -/
lemma third {f : A} (hf : y0 * d0 f + y1 * d1 f = 2 * f) :
    (-(d1 E)) ^ 3 * d0 (d0 (d0 f)) + 3 * (-(d1 E)) ^ 2 * d0 E * d1 (d0 (d0 f)) +
      3 * (-(d1 E)) * d0 E ^ 2 * d1 (d1 (d0 f)) + d0 E ^ 3 * d1 (d1 (d1 f)) =
    X d0 d1 E (X d0 d1 E (X d0 d1 E f) + 2 * (d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) * f) +
      2 * (d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) * X d0 d1 E f := by
  set K := d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2 with hK
  have h0 : d0 f = y0 * d0 (d0 f) + y1 * d1 (d0 f) := by
    have := congrArg d0 hf
    simp only [map_add, Derivation.leibniz, smul_eq_mul, D.y00, D.y10, D.comm, der_two] at this
    linear_combination -this
  have h1 : d1 f = y0 * d1 (d0 f) + y1 * d1 (d1 f) := by
    have := congrArg d1 hf
    simp only [map_add, Derivation.leibniz, smul_eq_mul, D.y01, D.y11, der_two] at this
    linear_combination -this
  have s1 : X d0 d1 E (X d0 d1 E f) + 2 * K * f =
      (d1 E) * (d1 E) * d0 (d0 f) - 2 * (d1 E * d0 E * d1 (d0 f)) + d0 E * d0 E * d1 (d1 f) := by
    have : X d0 d1 E (X d0 d1 E f) = X d0 d1 E (-(d1 E) * d0 f + d0 E * d1 f) := by rw [X_apply _ _ E f]
    rw [this]
    simp only [map_add, map_neg, Derivation.leibniz, smul_eq_mul, D.XE0, D.XE1]
    rw [X_apply, X_apply, D.comm]
    linear_combination (-K) * hf
  rw [s1]
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, D.XE0, D.XE1, der_two]
  simp only [X_apply, D.comm]
  linear_combination (-(2 * K)) * (-(d1 E) * h0 + d0 E * h1)

lemma e00 : y0 * d0 (d0 (d0 E)) + y1 * d1 (d0 (d0 E)) = 0 := by
  have := congrArg d0 D.e0
  simp only [map_add, Derivation.leibniz, smul_eq_mul, D.y00, D.y10, D.comm] at this
  linear_combination -this

lemma e01 : y0 * d1 (d0 (d0 E)) + y1 * d1 (d1 (d0 E)) = 0 := by
  have := congrArg d1 D.e0
  simp only [map_add, Derivation.leibniz, smul_eq_mul, D.y01, D.y11] at this
  linear_combination -this

lemma e11 : y0 * d1 (d1 (d0 E)) + y1 * d1 (d1 (d1 E)) = 0 := by
  have := congrArg d1 D.e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, D.y01, D.y11] at this
  linear_combination -this

lemma der_kappa (δ : Derivation ℝ A A) :
    δ κ = -(κ ^ 2 * δ (d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2)) := by
  have := congrArg δ D.inv
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at this
  linear_combination κ * this - (δ κ) * D.inv

/-- the degree of `K` is zero -/
lemma degK : y0 * d0 (d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) +
    y1 * d1 (d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) = 0 := by
  simp only [pow_two, map_sub, Derivation.leibniz, smul_eq_mul, D.comm]
  linear_combination d1 (d1 E) * D.e00 + d0 (d0 E) * D.e11 - 2 * d1 (d0 E) * D.e01

lemma degV (b0 b1 : A) (h00 : d0 b0 = 0) (h01 : d1 b0 = 0) (h10 : d0 b1 = 0) (h11 : d1 b1 = 0)
    (M0 M1 : A) (hM0 : y0 * d0 M0 + y1 * d1 M0 = 0) (hM1 : y0 * d0 M1 + y1 * d1 M1 = 0) :
    y0 * d0 (E * κ * (M0 * b0 + M1 * b1)) + y1 * d1 (E * κ * (M0 * b0 + M1 * b1)) =
      2 * (E * κ * (M0 * b0 + M1 * b1)) := by
  simp only [map_add, Derivation.leibniz, smul_eq_mul, D.der_kappa, h00, h01, h10, h11]
  linear_combination (κ * (M0 * b0 + M1 * b1)) * D.euler + (E * κ * b0) * hM0 + (E * κ * b1) * hM1
    - (E * (M0 * b0 + M1 * b1) * κ ^ 2) * D.degK

lemma v0' {c : A} (hc : 2 * c = 1) : E * κ * (d1 (d1 E) * a0 + (-d1 (d0 E)) * a1) =
    c * ((a0 * y0 + a1 * y1) * y0 - (-(d1 E) * a0 + d0 E * a1) * κ * d1 E) := by
  linear_combination (-(E * κ * (d1 (d1 E) * a0 + (-d1 (d0 E)) * a1))) * hc +
    c * (-(κ * (d1 (d1 E) * a0 + (-d1 (d0 E)) * a1)) * D.euler + κ * a0 * (-(d1 E) * D.e1 +
      y0 * (d1 (d1 E) * D.e0 - d1 (d0 E) * D.e1)) + κ * a1 * (d1 E * D.e0 +
      y0 * (d0 (d0 E) * D.e1 - d1 (d0 E) * D.e0)) + (a0 * y0 + a1 * y1) * y0 * D.inv)

lemma v1' {c : A} (hc : 2 * c = 1) : E * κ * ((-d1 (d0 E)) * a0 + d0 (d0 E) * a1) =
    c * ((a0 * y0 + a1 * y1) * y1 + (-(d1 E) * a0 + d0 E * a1) * κ * d0 E) := by
  linear_combination (-(E * κ * ((-d1 (d0 E)) * a0 + d0 (d0 E) * a1))) * hc +
    c * (-(κ * ((-d1 (d0 E)) * a0 + d0 (d0 E) * a1)) * D.euler + κ * a0 * (d1 E * D.e0 +
      y0 * (d0 (d0 E) * D.e1 - d1 (d0 E) * D.e0)) + κ * a1 * (-(d0 E) * D.e0 +
      y1 * (d0 (d0 E) * D.e1 - d1 (d0 E) * D.e0)) + (a0 * y0 + a1 * y1) * y1 * D.inv)

/-- the Landsberg condition becomes an equation for `K` along the field -/
lemma key
    (h0 : d0 E * d0 (d0 (d0 (E * κ * (d1 (d1 E) * a0 + (-d1 (d0 E)) * a1)))) +
      d1 E * d0 (d0 (d0 (E * κ * ((-d1 (d0 E)) * a0 + d0 (d0 E) * a1)))) = 0)
    (h1 : d0 E * d1 (d0 (d0 (E * κ * (d1 (d1 E) * a0 + (-d1 (d0 E)) * a1)))) +
      d1 E * d1 (d0 (d0 (E * κ * ((-d1 (d0 E)) * a0 + d0 (d0 E) * a1)))) = 0)
    (h2 : d0 E * d1 (d1 (d0 (E * κ * (d1 (d1 E) * a0 + (-d1 (d0 E)) * a1)))) +
      d1 E * d1 (d1 (d0 (E * κ * ((-d1 (d0 E)) * a0 + d0 (d0 E) * a1)))) = 0)
    (h3 : d0 E * d1 (d1 (d1 (E * κ * (d1 (d1 E) * a0 + (-d1 (d0 E)) * a1)))) +
      d1 E * d1 (d1 (d1 (E * κ * ((-d1 (d0 E)) * a0 + d0 (d0 E) * a1)))) = 0)
    {K : A} (hK : K = d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) :
    E * κ ^ 2 * (-(d1 E) * a0 + d0 E * a1) * (2 * K * X d0 d1 E (X d0 d1 E K) - 3 * X d0 d1 E K ^ 2) = 0 := by
  have g11 : y0 * d0 (-d1 (d0 E)) + y1 * d1 (-d1 (d0 E)) = 0 := by
    simp only [map_neg, D.comm]; linear_combination -D.e01
  have g22 : y0 * d0 (d1 (d1 E)) + y1 * d1 (d1 (d1 E)) = 0 := by
    simp only [D.comm]; linear_combination D.e11
  have t0 := D.third (D.degV a0 a1 D.a00 D.a01 D.a10 D.a11 _ _ g22 g11)
  have t1 := D.third (D.degV a0 a1 D.a00 D.a01 D.a10 D.a11 _ _ g11 D.e00)
  have inv := D.inv
  have dκ := D.der_kappa (X d0 d1 E)
  have XE0 := D.XE0
  have XE1 := D.XE1
  rw [← hK] at t0 t1 inv dκ XE0 XE1
  obtain ⟨c, hc, Xc⟩ : ∃ c : A, 2 * c = 1 ∧ X d0 d1 E c = 0 :=
    ⟨algebraMap ℝ A 2⁻¹, by rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]; norm_num, Derivation.map_algebraMap _ _⟩
  have v0 := D.v0' hc
  have v1 := D.v1' hc
  have euler := D.euler
  set p := a0 * y0 + a1 * y1 with hp
  set p' := -(d1 E) * a0 + d0 E * a1 with hp'
  set V0 := E * κ * (d1 (d1 E) * a0 + (-d1 (d0 E)) * a1) with hV0
  set V1 := E * κ * ((-d1 (d0 E)) * a0 + d0 (d0 E) * a1) with hV1
  have Xy0 : X d0 d1 E y0 = -(d1 E) := by rw [X_apply, D.y00, D.y01]; ring
  have Xy1 : X d0 d1 E y1 = d0 E := by rw [X_apply, D.y10, D.y11]; ring
  have Xa0 : X d0 d1 E a0 = 0 := by rw [X_apply, D.a00, D.a01]; ring
  have Xa1 : X d0 d1 E a1 = 0 := by rw [X_apply, D.a10, D.a11]; ring
  have Xp : X d0 d1 E p = p' := by
    simp only [hp, map_add, Derivation.leibniz, smul_eq_mul, Xy0, Xy1, Xa0, Xa1, hp']; ring
  have Xp' : X d0 d1 E p' = -(K * p) := by
    simp only [hp', map_add, map_neg, Derivation.leibniz, smul_eq_mul, XE0, XE1, Xa0, Xa1, hp]; ring
  set K1 := X d0 d1 E K with hK1
  have Xv0 : X d0 d1 E V0 = c * (p' * κ ^ 2 * K1 * d1 E) := by
    rw [v0]
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, Xc, Xp, Xp', dκ, XE1, Xy0]
    linear_combination (c * (p * d1 E - p' * y0)) * inv
  have Xv1 : X d0 d1 E V1 = -(c * (p' * κ ^ 2 * K1 * d0 E)) := by
    rw [v1]
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, Xc, Xp, Xp', dκ, XE0, Xy1]
    linear_combination (-c * (p * d0 E + p' * y1)) * inv
  rw [Xv0] at t0
  rw [Xv1] at t1
  have tot : d0 E * (X d0 d1 E (X d0 d1 E (c * (p' * κ ^ 2 * K1 * d1 E)) + 2 * K * V0) +
      2 * K * (c * (p' * κ ^ 2 * K1 * d1 E))) +
      d1 E * (X d0 d1 E (X d0 d1 E (-(c * (p' * κ ^ 2 * K1 * d0 E))) + 2 * K * V1) +
      2 * K * (-(c * (p' * κ ^ 2 * K1 * d0 E)))) = 0 := by
    rw [← t0, ← t1]
    linear_combination (-(d1 E)) ^ 3 * h0 + 3 * (-(d1 E)) ^ 2 * d0 E * h1 + 3 * (-(d1 E)) * d0 E ^ 2 * h2 +
      d0 E ^ 3 * h3
  set K2 := X d0 d1 E K1 with hK2
  have Xκ2 : X d0 d1 E (κ ^ 2) = -(2 * κ ^ 3 * K1) := by
    rw [pow_two, Derivation.leibniz, smul_eq_mul, dκ]; ring
  obtain ⟨β, hβ⟩ : ∃ β, β = p * κ * K1 + 2 * p' * κ ^ 3 * K1 ^ 2 - p' * κ ^ 2 * K2 + 2 * p' := ⟨_, rfl⟩
  have Xγ : X d0 d1 E (p' * κ * K1 + 2 * K * p) =
      -(K * p * κ * K1) - p' * κ ^ 2 * K1 ^ 2 + p' * κ * K2 + 2 * K1 * p + 2 * K * p' := by
    simp only [map_add, Derivation.leibniz, smul_eq_mul, Xp, Xp', dκ, der_two, ← hK1, ← hK2]; ring
  have Z0 : X d0 d1 E (c * (p' * κ ^ 2 * K1 * d1 E)) + 2 * K * V0 =
      c * (-(β * d1 E) + (p' * κ * K1 + 2 * K * p) * y0) := by
    rw [v0, hβ]
    simp only [Derivation.leibniz, smul_eq_mul, Xc, Xp', Xκ2, XE1, ← hK2]
    linear_combination (c * (-(p * κ * K1 * d1 E) + p' * κ * K1 * y0 - 2 * p' * d1 E)) * inv
  have Z1 : X d0 d1 E (-(c * (p' * κ ^ 2 * K1 * d0 E))) + 2 * K * V1 =
      c * (β * d0 E + (p' * κ * K1 + 2 * K * p) * y1) := by
    rw [v1, hβ]
    simp only [map_neg, Derivation.leibniz, smul_eq_mul, Xc, Xp', Xκ2, XE0, ← hK2]
    linear_combination (c * (p * κ * K1 * d0 E + p' * κ * K1 * y1 + 2 * p' * d0 E)) * inv
  rw [Z0, Z1] at tot
  have tot2 : c * (2 * E) * (X d0 d1 E (p' * κ * K1 + 2 * K * p) - β * K) = 0 := by
    rw [← euler, ← tot]
    generalize p' * κ * K1 + 2 * K * p = γ
    simp only [map_add, map_neg, Derivation.leibniz, smul_eq_mul, Xc, XE0, XE1, Xy0, Xy1]
    ring
  rw [Xγ, hβ] at tot2
  linear_combination tot2 - (E * (-(K * p * κ * K1) - p' * κ ^ 2 * K1 ^ 2 + p' * κ * K2 + 2 * K1 * p + 2 * K * p' -
    (p * κ * K1 + 2 * p' * κ ^ 3 * K1 ^ 2 - p' * κ ^ 2 * K2 + 2 * p') * K)) * hc +
    (2 * E * κ * p' * K2 - E * (-2 * p * K1 - 2 * p' * κ ^ 2 * K1 ^ 2 + p' * κ * K2)) * inv

lemma XW {K : A} (hK : K = d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) :
    X d0 d1 E (X d0 d1 E K ^ 2 * κ ^ 3) = κ ^ 4 * X d0 d1 E K *
      (2 * K * X d0 d1 E (X d0 d1 E K) - 3 * X d0 d1 E K ^ 2) := by
  have inv := D.inv
  have dκ := D.der_kappa (X d0 d1 E)
  rw [← hK] at inv dκ
  have e1 : X d0 d1 E K ^ 2 * κ ^ 3 = X d0 d1 E K * X d0 d1 E K * (κ * (κ * κ)) := by ring
  rw [e1]
  simp only [Derivation.leibniz, smul_eq_mul, dκ]
  linear_combination (-(2 * X d0 d1 E K * X d0 d1 E (X d0 d1 E K) * κ ^ 3)) * inv

lemma der_p' : X d0 d1 E (-(d1 E) * a0 + d0 E * a1) =
    -((d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) * (a0 * y0 + a1 * y1)) := by
  have Xa0 : X d0 d1 E a0 = 0 := by rw [X_apply, D.a00, D.a01]; ring
  have Xa1 : X d0 d1 E a1 = 0 := by rw [X_apply, D.a10, D.a11]; ring
  simp only [map_add, map_neg, Derivation.leibniz, smul_eq_mul, D.XE0, D.XE1, Xa0, Xa1]; ring

/-- `X` preserves functions of degree zero -/
lemma degX {f : A} (hf : y0 * d0 f + y1 * d1 f = 0) :
    y0 * d0 (X d0 d1 E f) + y1 * d1 (X d0 d1 E f) = 0 := by
  have h0 := congrArg d0 hf
  have h1 := congrArg d1 hf
  simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, D.y00, D.y10, D.y01, D.y11, D.comm] at h0 h1
  simp only [X_apply, map_add, map_neg, Derivation.leibniz, smul_eq_mul, D.comm]
  linear_combination (-(d1 E)) * h0 + d0 E * h1 + d0 f * D.e1 - d1 f * D.e0

lemma degW {K : A} (hK : K = d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) :
    y0 * d0 (X d0 d1 E K ^ 2 * κ ^ 3) + y1 * d1 (X d0 d1 E K ^ 2 * κ ^ 3) = 0 := by
  have h1 := D.degX D.degK
  have h2 := D.degK
  have k0 := D.der_kappa d0
  have k1 := D.der_kappa d1
  rw [← hK] at h1 h2 k0 k1
  have e1 : X d0 d1 E K ^ 2 * κ ^ 3 = X d0 d1 E K * X d0 d1 E K * (κ * (κ * κ)) := by ring
  rw [e1]
  simp only [Derivation.leibniz, smul_eq_mul, k0, k1]
  linear_combination (2 * X d0 d1 E K * κ ^ 3) * h1 - (3 * X d0 d1 E K ^ 2 * κ ^ 4) * h2

/-- degree zero and constant along the field implies vanishing gradient -/
lemma grad {f : A} (hf : y0 * d0 f + y1 * d1 f = 0) (hX : X d0 d1 E f = 0) : E * d0 f = 0 ∧ E * d1 f = 0 := by
  rw [X_apply] at hX
  constructor <;> apply two_cancel
  · linear_combination (-d0 f) * D.euler + d0 E * hf - y1 * hX
  · linear_combination (-d1 f) * D.euler + d1 E * hf + y0 * hX

lemma cubic {K : A} (hK : K = d0 (d0 E) * d1 (d1 E) - d1 (d0 E) ^ 2) (h : X d0 d1 E K = 0) :
    E * X d0 d1 E (d0 (d0 E)) = 0 ∧ E * X d0 d1 E (d1 (d0 E)) = 0 ∧ E * X d0 d1 E (d1 (d1 E)) = 0 := by
  have Xy0 : X d0 d1 E y0 = -(d1 E) := by rw [X_apply, D.y00, D.y01]; ring
  have Xy1 : X d0 d1 E y1 = d0 E := by rw [X_apply, D.y10, D.y11]; ring
  have c0 := congrArg (X d0 d1 E) D.e0
  have c1 := congrArg (X d0 d1 E) D.e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Xy0, Xy1] at c0 c1
  rw [X_apply _ _ E (d0 E)] at c0
  rw [X_apply _ _ E (d1 E), D.comm] at c1
  rw [hK, pow_two, map_sub, Derivation.leibniz, Derivation.leibniz] at h
  simp only [smul_eq_mul] at h
  have E2 : 2 * E = y0 ^ 2 * d0 (d0 E) + 2 * y0 * y1 * d1 (d0 E) + y1 ^ 2 * d1 (d1 E) := by
    linear_combination (-1 : A) * D.euler + y0 * D.e0 + y1 * D.e1
  set P := X d0 d1 E (d0 (d0 E))
  set Q := X d0 d1 E (d1 (d0 E))
  set R := X d0 d1 E (d1 (d1 E))
  have p0 : y0 * P + y1 * Q = 0 := by linear_combination -c0
  have p1 : y0 * Q + y1 * R = 0 := by linear_combination -c1
  refine ⟨?_, ?_, ?_⟩ <;> apply two_cancel <;> rw [← mul_assoc, E2]
  · linear_combination y1 ^ 2 * h + (y0 * d0 (d0 E) + 2 * y1 * d1 (d0 E)) * p0 - y1 * d0 (d0 E) * p1
  · linear_combination (-(y0 * y1)) * h + (y0 * d0 (d0 E)) * p1 + (y1 * d1 (d1 E)) * p0
  · linear_combination y0 ^ 2 * h + (y1 * d1 (d1 E) + 2 * y0 * d1 (d0 E)) * p1 - y0 * d1 (d1 E) * p0

end Data
end algebra

section analysis
open scoped ContDiff

abbrev V := Fin 2 → ℝ
def Om : Set V := {0}ᶜ
lemma Om_open : IsOpen Om := isOpen_compl_singleton

open Classical in
noncomputable def ext (f : Om → ℝ) : V → ℝ := fun y => if h : y ∈ Om then f ⟨y, h⟩ else 0

lemma ext_eq (f : Om → ℝ) {y : V} (h : y ∈ Om) : ext f y = f ⟨y, h⟩ := dif_pos h

/-- smooth functions off the origin -/
noncomputable def Sm : Subalgebra ℝ (Om → ℝ) where
  carrier := {f | ContDiffOn ℝ (⊤ : ℕ∞) (ext f) Om}
  mul_mem' {f g} hf hg := (ContDiffOn.mul hf hg).congr fun y h => by simp [ext_eq _ h]
  add_mem' {f g} hf hg := (ContDiffOn.add hf hg).congr fun y h => by simp [ext_eq _ h]
  algebraMap_mem' r := (contDiffOn_const (c := r)).congr fun y h => by simp [ext_eq _ h]

noncomputable def mk (g : V → ℝ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Om) : Sm :=
  ⟨fun y => g y, hg.congr fun y h => by rw [ext_eq _ h]⟩

lemma mk_val (g : V → ℝ) (hg) (y : Om) : (mk g hg).1 y = g y := rfl

lemma sm_ext {f g : Sm} (h : ∀ y, f.1 y = g.1 y) : f = g := Subtype.ext (funext h)

lemma ev {f : V → ℝ} {y : V} (hy : y ∈ Om) {g : V → ℝ} (h : ∀ z ∈ Om, f z = g z) : f =ᶠ[nhds y] g :=
  Filter.eventually_of_mem (Om_open.mem_nhds hy) h

lemma dfa {g : V → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Om) {y : V} (hy : y ∈ Om) : DifferentiableAt ℝ g y :=
  (hg.contDiffAt (Om_open.mem_nhds hy)).differentiableAt (by simp)

lemma smooth_d {g : V → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Om) (e : V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ g y e) Om :=
  (hg.fderiv_of_isOpen Om_open (by simp)).clm_apply contDiffOn_const

noncomputable def der (e : V) : Derivation ℝ Sm Sm := Derivation.mk'
  { toFun := fun f => mk (fun y => fderiv ℝ (ext f.1) y e) (smooth_d f.2 e)
    map_add' := fun f g => sm_ext fun y => by
      change fderiv ℝ (ext (f.1 + g.1)) y e = fderiv ℝ (ext f.1) y e + fderiv ℝ (ext g.1) y e
      rw [(ev y.2 (g := fun z => ext f.1 z + ext g.1 z) fun z hz => by simp [ext_eq _ hz]).fderiv_eq,
        fderiv_fun_add (dfa f.2 y.2) (dfa g.2 y.2)]; rfl
    map_smul' := fun c f => sm_ext fun y => by
      change fderiv ℝ (ext (c • f.1)) y e = c * fderiv ℝ (ext f.1) y e
      rw [(ev y.2 (g := fun z => c * ext f.1 z) fun z hz => by simp [ext_eq _ hz]).fderiv_eq,
        fderiv_const_mul (dfa f.2 y.2)]; rfl }
  (fun f g => sm_ext fun y => by
      change fderiv ℝ (ext (f.1 * g.1)) y e = f.1 y * fderiv ℝ (ext g.1) y e + g.1 y * fderiv ℝ (ext f.1) y e
      rw [(ev y.2 (g := fun z => ext f.1 z * ext g.1 z) fun z hz => by simp [ext_eq _ hz]).fderiv_eq,
        fderiv_fun_mul (dfa f.2 y.2) (dfa g.2 y.2)]
      simp [ext_eq _ y.2])

lemma der_val (e : V) (f : Sm) {g : V → ℝ} (h : ∀ z ∈ Om, g z = ext f.1 z) (y : Om) :
    (der e f).1 y = fderiv ℝ g y e := by
  change fderiv ℝ (ext f.1) y e = _
  rw [(ev y.2 h).fderiv_eq]

lemma der_comm (e e' : V) (f : Sm) : der e (der e' f) = der e' (der e f) := by
  apply sm_ext
  intro y
  have key : ∀ e e' : V, (der e (der e' f)).1 y = fderiv ℝ (fderiv ℝ (ext f.1)) y e e' := by
    intro e e'
    rw [der_val e (der e' f) (g := fun z => fderiv ℝ (ext f.1) z e') (fun z hz => by rw [ext_eq _ hz]; rfl)]
    have h1 : DifferentiableAt ℝ (fderiv ℝ (ext f.1)) y :=
      ((f.2.fderiv_of_isOpen Om_open (m := (⊤ : ℕ∞)) (by simp)).contDiffAt (Om_open.mem_nhds y.2)).differentiableAt (by simp)
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  rw [key, key]
  have : IsSymmSndFDerivAt ℝ (ext f.1) y :=
    (f.2.contDiffAt (Om_open.mem_nhds y.2)).isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]; 
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.2 le_top)
  exact this e e'

open OMA.S_arxiv_1908_10910_c2

noncomputable def dd (i : Fin 2) : Derivation ℝ Sm Sm := der (Pi.single i 1)

lemma pd_eq (i : Fin 2) (f : Sm) {g : V → ℝ} (h : ∀ z ∈ Om, g z = ext f.1 z) :
    ∀ z ∈ Om, pd i g z = ext (dd i f).1 z := fun z hz => by
  rw [ext_eq _ hz, dd, der_val _ f h ⟨z, hz⟩]; rfl

lemma lin2 (L : V →L[ℝ] ℝ) (y : V) : L y = y 0 * L (Pi.single 0 1) + y 1 * L (Pi.single 1 1) := by
  have : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [this]
  simp

lemma dd_val (i : Fin 2) (f : Sm) (y : Om) : (dd i f).1 y = fderiv ℝ (ext f.1) y (Pi.single i 1) := rfl

lemma fd_apply (f : Sm) (y : Om) (v : V) :
    fderiv ℝ (ext f.1) y v = v 0 * (dd 0 f).1 y + v 1 * (dd 1 f).1 y := by
  rw [lin2]; rfl

lemma const_of {f : Sm} (h0 : dd 0 f = 0) (h1 : dd 1 f = 0) (y z : Om) : f.1 y = f.1 z := by
  have hz : ∀ y ∈ Om, fderiv ℝ (ext f.1) y = 0 := fun y hy => by
    ext1 v
    rw [fd_apply f ⟨y, hy⟩, h0, h1]; simp
  have hp : IsPreconnected Om :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : V)).isPreconnected
  have := Om_open.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hp (fun y hy => (dfa f.2 hy).differentiableWithinAt)
    (fun y hy => hz y hy) y.2 z.2
  rwa [ext_eq _ y.2, ext_eq _ z.2] at this

noncomputable def Y (i : Fin 2) : Sm := mk (fun y => y i) (contDiff_apply ℝ ℝ i).contDiffOn

lemma Y_val (i : Fin 2) (y : Om) : (Y i).1 y = y.1 i := rfl

lemma dY (i j : Fin 2) : dd i (Y j) = if i = j then 1 else 0 := by
  apply sm_ext
  intro y
  rw [dd, der_val _ (Y j) (g := fun z => z j) (fun z hz => by rw [ext_eq _ hz]; rfl)]
  have : fderiv ℝ (fun z : V => z j) y = ContinuousLinearMap.proj j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).fderiv
  rw [this]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Pi.single_apply, Ne.symm h]

lemma scale_mem {y : V} (hy : y ∈ Om) {c : ℝ} (hc : 0 < c) : c • y ∈ Om := by
  simp only [Om, Set.mem_compl_iff, Set.mem_singleton_iff] at *
  exact smul_ne_zero hc.ne' hy

lemma scale_inv {f : Sm} (h : Y 0 * dd 0 f + Y 1 * dd 1 f = 0) {y : V} (hy : y ∈ Om) {c : ℝ} (hc : 0 < c) :
    ext f.1 (c • y) = ext f.1 y := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ext f.1 (Real.exp t • y)) 0 t := by
    intro t
    have hm := scale_mem hy (Real.exp_pos t)
    have h1 := (dfa f.2 hm).hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_exp t).smul_const y)
    have h2 : fderiv ℝ (ext f.1) (Real.exp t • y) (Real.exp t • y) = 0 := by
      rw [fd_apply f ⟨_, hm⟩]
      exact congrFun (congrArg Subtype.val h) ⟨_, hm⟩
    rw [h2] at h1
    exact h1
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) (Real.log c) 0
  simpa [Real.exp_log hc] using this

lemma exists_crit {f : Sm} (h : Y 0 * dd 0 f + Y 1 * dd 1 f = 0) : ∃ y : Om, (dd 0 f).1 y = 0 ∧ (dd 1 f).1 y = 0 := by
  have hsub : Metric.sphere (0 : V) 1 ⊆ Om := fun y hy h0 => by
    rw [Set.mem_singleton_iff] at h0; subst h0; simp at hy
  obtain ⟨y, hy, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) (f.2.continuousOn.mono hsub)
  refine ⟨⟨y, hsub hy⟩, ?_⟩
  have hl : IsLocalMax (ext f.1) y := by
    refine Filter.eventually_of_mem (Om_open.mem_nhds (hsub hy)) fun z hz => ?_
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [← scale_inv h hz (inv_pos.2 hz0)]
    apply hmax
    simp [norm_smul, hz0.ne']
  have := hl.fderiv_eq_zero
  rw [dd_val, dd_val]
  simp only [this]
  exact ⟨rfl, rfl⟩

lemma eval_mul (f g : Sm) (y : Om) : (f * g).1 y = f.1 y * g.1 y := rfl

lemma cancel {f g : Sm} (hf : ∀ y, f.1 y ≠ 0) (h : f * g = 0) : g = 0 := by
  apply sm_ext; intro y
  have := congrFun (congrArg Subtype.val h) y
  exact (mul_eq_zero.1 this).resolve_left (hf y)

/-- If the Landsberg equation holds for one nonzero covector, all third derivatives of `E` vanish. -/
lemma third_zero {E κ : Sm} {a0 a1 : ℝ}
    (D : Data (dd 0) (dd 1) (Y 0) (Y 1) E κ (algebraMap ℝ Sm a0) (algebraMap ℝ Sm a1))
    (hE : ∀ y, E.1 y ≠ 0) (ha : a0 ≠ 0 ∨ a1 ≠ 0)
    (h : ∀ i j k : Fin 2,
      dd 0 E * dd i (dd j (dd k (E * κ * (dd 1 (dd 1 E) * algebraMap ℝ Sm a0 + (-dd 1 (dd 0 E)) * algebraMap ℝ Sm a1)))) +
      dd 1 E * dd i (dd j (dd k (E * κ * ((-dd 1 (dd 0 E)) * algebraMap ℝ Sm a0 + dd 0 (dd 0 E) * algebraMap ℝ Sm a1)))) = 0) :
    ∀ i j k : Fin 2, dd i (dd j (dd k E)) = 0 := by
  have hκ : ∀ y, κ.1 y ≠ 0 := fun y h0 => by
    have := congrFun (congrArg Subtype.val D.inv) y
    rw [eval_mul, h0, mul_zero] at this
    exact zero_ne_one this
  have hKne : ∀ y, (dd 0 (dd 0 E) * dd 1 (dd 1 E) - dd 1 (dd 0 E) ^ 2).1 y ≠ 0 := fun y h0 => by
    have := congrFun (congrArg Subtype.val D.inv) y
    rw [eval_mul, h0, zero_mul] at this
    exact zero_ne_one this
  have key := D.key (h 0 0 0) (h 1 0 0) (h 1 1 0) (h 1 1 1) rfl
  have xw := D.XW rfl
  have dw := D.degW rfl
  have dp := D.der_p'
  have dK := D.degK
  have hcub := D.cubic rfl
  set K := dd 0 (dd 0 E) * dd 1 (dd 1 E) - dd 1 (dd 0 E) ^ 2 with hK
  set Z := X (dd 0) (dd 1) E (X (dd 0) (dd 1) E K ^ 2 * κ ^ 3)
  set p' := -(dd 1 E) * algebraMap ℝ Sm a0 + dd 0 E * algebraMap ℝ Sm a1
  have hpZ : p' * Z = 0 := by
    have : (E * κ ^ 2) * (p' * Z) = 0 := by
      rw [xw]; linear_combination (κ ^ 4 * X (dd 0) (dd 1) E K) * key
    exact cancel (fun y => by
      change E.1 y * (κ.1 y) ^ 2 ≠ 0
      exact mul_ne_zero (hE y) (pow_ne_zero _ (hκ y))) this
  have hZ : Z = 0 := by
    apply sm_ext; intro y
    change Z.1 y = 0
    by_cases h0 : p'.1 y = 0
    · have h1 := congrArg (X (dd 0) (dd 1) E) hpZ
      rw [Derivation.leibniz, dp, map_zero, smul_eq_mul, smul_eq_mul] at h1
      have h2 := congrFun (congrArg Subtype.val h1) y
      change p'.1 y * _ + Z.1 y * -(K.1 y * (a0 * y.1 0 + a1 * y.1 1)) = 0 at h2
      rw [h0, zero_mul, zero_add] at h2
      refine (mul_eq_zero.1 h2).resolve_right ?_
      refine neg_ne_zero.2 (mul_ne_zero (hKne y) fun h3 => ?_)
      have h4 : -((dd 1 E).1 y) * a0 + (dd 0 E).1 y * a1 = 0 := h0
      have h5 : y.1 0 * (dd 0 E).1 y + y.1 1 * (dd 1 E).1 y = 2 * E.1 y :=
        congrFun (congrArg Subtype.val D.euler) y
      have h6 : 2 * E.1 y * a0 = 0 := by
        rw [← h5]; linear_combination (dd 0 E).1 y * h3 - y.1 1 * h4
      have h7 : 2 * E.1 y * a1 = 0 := by
        rw [← h5]; linear_combination (dd 1 E).1 y * h3 + y.1 0 * h4
      have h8 : 2 * E.1 y ≠ 0 := mul_ne_zero two_ne_zero (hE y)
      rcases ha with h | h
      · exact h ((mul_eq_zero.1 h6).resolve_left h8)
      · exact h ((mul_eq_zero.1 h7).resolve_left h8)
    · exact (mul_eq_zero.1 (congrFun (congrArg Subtype.val hpZ) y)).resolve_left h0
  obtain ⟨g0, g1⟩ := D.grad dw hZ
  have hW := const_of (cancel hE g0) (cancel hE g1)
  obtain ⟨y, hy0, hy1⟩ := exists_crit dK
  have hK1y : (X (dd 0) (dd 1) E K).1 y = 0 := by
    rw [X_apply]
    change -((dd 1 E).1 y) * (dd 0 K).1 y + (dd 0 E).1 y * (dd 1 K).1 y = 0
    rw [hy0, hy1]; ring
  have hK1 : X (dd 0) (dd 1) E K = 0 := by
    apply sm_ext; intro z
    have h1 := hW z y
    change (X (dd 0) (dd 1) E K).1 z ^ 2 * (κ.1 z) ^ 3 = (X (dd 0) (dd 1) E K).1 y ^ 2 * (κ.1 y) ^ 3 at h1
    rw [hK1y, zero_pow two_ne_zero, zero_mul] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ (hκ z)))
  obtain ⟨c0, c1, c2⟩ := hcub hK1
  have r0 := D.grad D.e00 (cancel hE c0)
  have r1 := D.grad (f := dd 1 (dd 0 E)) (by rw [D.comm]; exact D.e01) (cancel hE c1)
  have r2 := D.grad (f := dd 1 (dd 1 E)) (by simp only [D.comm]; linear_combination D.e11) (cancel hE c2)
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact cancel hE r0.1
  · change dd 0 (dd 0 (dd 1 E)) = 0; rw [D.comm]; exact cancel hE r1.1
  · exact cancel hE r1.1
  · exact cancel hE r2.1
  · exact cancel hE r0.2
  · change dd 1 (dd 0 (dd 1 E)) = 0; rw [D.comm]; exact cancel hE r1.2
  · exact cancel hE r1.2
  · exact cancel hE r2.2

lemma pd_cmul (i : Fin 2) (c : ℝ) (g : V → ℝ) (y : V) : pd i (fun z => c * g z) y = c * pd i g y := by
  have : fderiv ℝ (fun z => c * g z) y = c • fderiv ℝ g y := by
    change fderiv ℝ (c • g) y = _
    rw [fderiv_const_smul_field]; rfl
  rw [pd, this]; rfl

section norm
variable {N : V → ℝ} (hN : IsMinkowskiNorm N)
include hN

/-- the energy -/
noncomputable def En : Sm := mk (fun v => N v ^ 2 / 2) ((hN.smooth.pow 2).div_const 2)

lemma En_eq : ∀ z ∈ Om, (fun v => N v ^ 2 / 2) z = ext (En hN).1 z := fun z hz => by
  rw [ext_eq _ hz]; rfl

lemma En_ne (y : Om) : (En hN).1 y ≠ 0 := by
  have := hN.pos y.1 y.2
  change N y.1 ^ 2 / 2 ≠ 0
  positivity

lemma hess (i j : Fin 2) (y : Om) : pd i (pd j fun v => N v ^ 2 / 2) y.1 = (dd i (dd j (En hN))).1 y := by
  rw [pd_eq i _ (pd_eq j _ (En_eq hN)) y.1 y.2, ext_eq _ y.2]

lemma exists_data : ∃ κ : Sm, ∀ a0 a1 : ℝ,
    Data (dd 0) (dd 1) (Y 0) (Y 1) (En hN) κ (algebraMap ℝ Sm a0) (algebraMap ℝ Sm a1) := by
  set K : Sm := dd 0 (dd 0 (En hN)) * dd 1 (dd 1 (En hN)) - dd 1 (dd 0 (En hN)) ^ 2 with hK
  have hpos : ∀ y : Om, 0 < K.1 y := by
    intro y
    have h1 := (hN.convex y.1 y.2).det_pos
    rw [Matrix.det_fin_two] at h1
    simp only [Matrix.of_apply, hess hN] at h1
    rw [show dd 0 (dd 1 (En hN)) = dd 1 (dd 0 (En hN)) from der_comm _ _ _] at h1
    change 0 < (dd 0 (dd 0 (En hN))).1 y * (dd 1 (dd 1 (En hN))).1 y - (dd 1 (dd 0 (En hN))).1 y ^ 2
    rw [pow_two]; exact h1
  refine ⟨mk (fun y => (ext K.1 y)⁻¹) (K.2.inv fun y hy => by rw [ext_eq _ hy]; exact (hpos _).ne'), fun a0 a1 => ?_⟩
  refine ⟨fun f => der_comm _ _ f, by simp [dY], by simp [dY], by simp [dY], by simp [dY],
    Derivation.map_algebraMap _ _, Derivation.map_algebraMap _ _, Derivation.map_algebraMap _ _,
    Derivation.map_algebraMap _ _, ?_, ?_⟩
  · apply sm_ext
    intro y
    change y.1 0 * (dd 0 (En hN)).1 y + y.1 1 * (dd 1 (En hN)).1 y = 2 * (En hN).1 y
    rw [← fd_apply]
    have h1 := (dfa (En hN).2 y.2).hasFDerivAt
    have h2 : HasDerivAt (fun c : ℝ => c • y.1) y.1 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const y.1
    have h3 : HasDerivAt (fun c : ℝ => ext (En hN).1 (c • y.1)) (fderiv ℝ (ext (En hN).1) y.1 y.1) 1 := by
      have h1' : HasFDerivAt (ext (En hN).1) (fderiv ℝ (ext (En hN).1) y.1) ((1 : ℝ) • y.1) := by
        rw [one_smul]; exact h1
      exact h1'.comp_hasDerivAt (1 : ℝ) h2
    have h4 : HasDerivAt (fun c : ℝ => c ^ 2 * (En hN).1 y) (2 * (En hN).1 y) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const ((En hN).1 y)
    refine h3.unique (h4.congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with c hc
    rw [ext_eq _ (scale_mem y.2 hc)]
    change N (c • y.1) ^ 2 / 2 = c ^ 2 * (N y.1 ^ 2 / 2)
    rw [hN.homogeneous c _ hc]; ring
  · apply sm_ext
    intro y
    change K.1 y * (ext K.1 y.1)⁻¹ = 1
    rw [ext_eq _ y.2]; exact mul_inv_cancel₀ (hpos y).ne'

/-- The vector `E · Hess(E)⁻¹ a`. -/
noncomputable def Vf (κ : Sm) (a : Fin 2 → ℝ) : Fin 2 → Sm :=
  ![En hN * κ * (dd 1 (dd 1 (En hN)) * algebraMap ℝ Sm (a 0) + (-dd 1 (dd 0 (En hN))) * algebraMap ℝ Sm (a 1)),
    En hN * κ * ((-dd 1 (dd 0 (En hN))) * algebraMap ℝ Sm (a 0) + dd 0 (dd 0 (En hN)) * algebraMap ℝ Sm (a 1))]

noncomputable def Pf (a : Fin 2 → ℝ) : Sm := algebraMap ℝ Sm (a 0) * Y 0 + algebraMap ℝ Sm (a 1) * Y 1

lemma spray_eq {κ : Sm} (hκ : ∀ a0 a1 : ℝ,
      Data (dd 0) (dd 1) (Y 0) (Y 1) (En hN) κ (algebraMap ℝ Sm a0) (algebraMap ℝ Sm a1))
    {σ : V → ℝ} {x : V} (hσ : DifferentiableAt ℝ σ x) (i : Fin 2) :
    ∀ y ∈ Om, spray (fun x y => Real.exp (σ x) * N y) i x y =
      ext (Pf (fun r => pd r σ x) * Y i - Vf hN κ (fun r => pd r σ x) i).1 y := by
  intro y hy
  set a : Fin 2 → ℝ := fun r => pd r σ x with ha
  have D := hκ (a 0) (a 1)
  rw [ext_eq _ hy]
  set z : Om := ⟨y, hy⟩
  set c := Real.exp (σ x) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  have hG : ∀ i j, metricTensor (fun x y => Real.exp (σ x) * N y) x y i j = c * (dd i (dd j (En hN))).1 z := by
    intro i j
    have e1 : (fun v => (Real.exp (σ x) * N v) ^ 2 / 2) = fun v => c * (N v ^ 2 / 2) := by
      ext v; rw [hc]; ring
    have e2 : (pd j fun v => c * (N v ^ 2 / 2)) = fun v => c * pd j (fun v => N v ^ 2 / 2) v :=
      funext fun v => pd_cmul j c _ v
    rw [metricTensor, Matrix.of_apply, e1, e2, pd_cmul, hess hN i j z]
  have hw : ∀ h, (∑ r, y r * pd r (fun x' => pd h (fun v => (Real.exp (σ x') * N v) ^ 2) y) x -
      pd h (fun x' => (Real.exp (σ x') * N y) ^ 2) x) =
      4 * c * ((Pf a).1 z * (dd h (En hN)).1 z - a h * (En hN).1 z) := by
    intro h
    have hexp : HasFDerivAt (fun x' => Real.exp (σ x') ^ 2) ((2 * c) • fderiv ℝ σ x) x := by
      have := (hσ.hasFDerivAt.exp).pow 2
      refine this.congr_fderiv ?_
      ext1 v
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hc, nsmul_eq_mul]
      push_cast; ring
    have hpdexp : ∀ r (b : ℝ), pd r (fun x' => Real.exp (σ x') ^ 2 * b) x = 2 * c * a r * b := by
      intro r b
      rw [pd, (hexp.mul_const b).fderiv]
      simp [ha, pd]; ring
    have e1 : ∀ x', pd h (fun v => (Real.exp (σ x') * N v) ^ 2) y =
        Real.exp (σ x') ^ 2 * (2 * (dd h (En hN)).1 z) := by
      intro x'
      have : (fun v => (Real.exp (σ x') * N v) ^ 2) = fun v => (2 * Real.exp (σ x') ^ 2) * (N v ^ 2 / 2) := by
        ext v; ring
      rw [this, pd_cmul, pd_eq h _ (En_eq hN) y hy, ext_eq _ hy]; ring
    have e2 : (fun x' => (Real.exp (σ x') * N y) ^ 2) = fun x' => Real.exp (σ x') ^ 2 * (2 * (En hN).1 z) := by
      ext x'
      change _ = Real.exp (σ x') ^ 2 * (2 * (N y ^ 2 / 2)); ring
    simp only [e1, e2, hpdexp, Fin.sum_univ_two]
    change _ = 4 * c * ((a 0 * y 0 + a 1 * y 1) * _ - _)
    ring
  have hdet : IsUnit (metricTensor (fun x y => Real.exp (σ x) * N y) x y).det := by
    rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
    simp only [hG]
    rw [show dd 0 (dd 1 (En hN)) = dd 1 (dd 0 (En hN)) from der_comm _ _ _]
    have h1 := congrFun (congrArg Subtype.val D.inv) z
    change ((dd 0 (dd 0 (En hN))).1 z * (dd 1 (dd 1 (En hN))).1 z - (dd 1 (dd 0 (En hN))).1 z ^ 2) * κ.1 z = 1 at h1
    intro h0
    have h2 : c ^ 2 * ((dd 0 (dd 0 (En hN))).1 z * (dd 1 (dd 1 (En hN))).1 z - (dd 1 (dd 0 (En hN))).1 z ^ 2) = 0 := by
      linear_combination h0
    rw [(mul_eq_zero.1 h2).resolve_left (by positivity), zero_mul] at h1
    exact zero_ne_one h1
  let S : Fin 2 → ℝ := fun i => (Pf a * Y i - Vf hN κ a i).1 z
  have hGS : (fun h => (∑ r, y r * pd r (fun x' => pd h (fun v => (Real.exp (σ x') * N v) ^ 2) y) x -
      pd h (fun x' => (Real.exp (σ x') * N y) ^ 2) x)) =
      (metricTensor (fun x y => Real.exp (σ x) * N y) x y).mulVec ((4 : ℝ) • S) := by
    ext h
    rw [hw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hG, hG]
    have e0 := congrFun (congrArg Subtype.val D.e0) z
    have e1 := congrFun (congrArg Subtype.val D.e1) z
    have i1 := congrFun (congrArg Subtype.val D.inv) z
    have s0 : S 0 = (Pf a).1 z * y 0 - (En hN).1 z * κ.1 z *
      ((dd 1 (dd 1 (En hN))).1 z * a 0 + (-(dd 1 (dd 0 (En hN))).1 z) * a 1) := rfl
    have s1 : S 1 = (Pf a).1 z * y 1 - (En hN).1 z * κ.1 z *
      ((-(dd 1 (dd 0 (En hN))).1 z) * a 0 + (dd 0 (dd 0 (En hN))).1 z * a 1) := rfl
    change ((dd 0 (dd 0 (En hN))).1 z * (dd 1 (dd 1 (En hN))).1 z - (dd 1 (dd 0 (En hN))).1 z ^ 2) * κ.1 z = 1 at i1
    change (dd 0 (En hN)).1 z = y 0 * (dd 0 (dd 0 (En hN))).1 z + y 1 * (dd 1 (dd 0 (En hN))).1 z at e0
    change (dd 1 (En hN)).1 z = y 0 * (dd 1 (dd 0 (En hN))).1 z + y 1 * (dd 1 (dd 1 (En hN))).1 z at e1
    rw [Pi.smul_apply, Pi.smul_apply, s0, s1, smul_eq_mul, smul_eq_mul]
    fin_cases h
    · change 4 * c * ((Pf a).1 z * (dd 0 (En hN)).1 z - a 0 * (En hN).1 z) =
        c * (dd 0 (dd 0 (En hN))).1 z * _ + c * (dd 0 (dd 1 (En hN))).1 z * _
      rw [show dd 0 (dd 1 (En hN)) = dd 1 (dd 0 (En hN)) from der_comm _ _ _]
      linear_combination 4 * c * (Pf a).1 z * e0 + 4 * c * a 0 * (En hN).1 z * i1
    · change 4 * c * ((Pf a).1 z * (dd 1 (En hN)).1 z - a 1 * (En hN).1 z) =
        c * (dd 1 (dd 0 (En hN))).1 z * _ + c * (dd 1 (dd 1 (En hN))).1 z * _
      linear_combination 4 * c * (Pf a).1 z * e1 + 4 * c * a 1 * (En hN).1 z * i1
  have : spray (fun x y => Real.exp (σ x) * N y) i x y = 1 / 4 *
      ((metricTensor (fun x y => Real.exp (σ x) * N y) x y)⁻¹.mulVec (fun h =>
        (∑ r, y r * pd r (fun x' => pd h (fun v => (Real.exp (σ x') * N v) ^ 2) y) x -
      pd h (fun x' => (Real.exp (σ x') * N y) ^ 2) x))) i := rfl
  rw [this, hGS, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  change 1 / 4 * (4 * S i) = S i
  ring

lemma quad3 (a : Fin 2 → ℝ) (i j k h : Fin 2) : dd h (dd k (dd j (Pf a * Y i))) = 0 := by
  have h2 : ∀ δ : Derivation ℝ Sm Sm, δ (Pf a) = algebraMap ℝ Sm (a 0) * δ (Y 0) + algebraMap ℝ Sm (a 1) * δ (Y 1) := by
    intro δ
    simp only [Pf, map_add, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero]
  have h3 : ∀ m l : Fin 2, ∃ r : ℝ, dd m (Y l) = algebraMap ℝ Sm r := by
    intro m l; rw [dY]; split_ifs
    · exact ⟨1, (map_one _).symm⟩
    · exact ⟨0, (map_zero _).symm⟩
  have h4 : ∀ m, ∃ r : ℝ, dd m (Pf a) = algebraMap ℝ Sm r := by
    intro m
    obtain ⟨r0, e0⟩ := h3 m 0
    obtain ⟨r1, e1⟩ := h3 m 1
    exact ⟨a 0 * r0 + a 1 * r1, by rw [h2, e0, e1]; simp⟩
  obtain ⟨r1, e1⟩ := h3 j i
  obtain ⟨r2, e2⟩ := h4 j
  obtain ⟨r3, e3⟩ := h3 k i
  obtain ⟨r4, e4⟩ := h4 k
  simp only [map_add, Derivation.leibniz, smul_eq_mul, e1, e2, e3, e4, Derivation.map_algebraMap, mul_zero, zero_add, map_zero, add_zero]

lemma berwald_val {κ : Sm} (hκ : ∀ a0 a1 : ℝ,
      Data (dd 0) (dd 1) (Y 0) (Y 1) (En hN) κ (algebraMap ℝ Sm a0) (algebraMap ℝ Sm a1))
    {σ : V → ℝ} {x : V} (hσ : DifferentiableAt ℝ σ x) (i j k h : Fin 2) (y : Om) :
    berwaldTensor (fun x y => Real.exp (σ x) * N y) i j k h x y.1 =
      -(dd h (dd k (dd j (Vf hN κ (fun r => pd r σ x) i)))).1 y := by
  rw [berwaldTensor, pd_eq h _ (pd_eq k _ (pd_eq j _ (spray_eq hN hκ hσ i))) y.1 y.2, ext_eq _ y.2]
  rw [map_sub, map_sub, map_sub, quad3 hN, zero_sub]; rfl

end norm

end analysis
end UniAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10910_c2.main := by
  intro N U σ hN hU hσ hL
  obtain ⟨κ, hκ⟩ := UniAux.exists_data hN
  have hσ' : ∀ x ∈ U, DifferentiableAt ℝ σ x := fun x hx => hσ.differentiableAt (hU.mem_nhds hx)
  by_cases hz : ∀ x ∈ U, fderiv ℝ σ x = 0
  · refine ⟨fun x hx y hy i j k h => ?_, Or.inl hz⟩
    have := UniAux.berwald_val hN hκ (hσ' x hx) i j k h ⟨y, hy⟩
    rw [this]
    have h0 : (fun r => OMA.S_arxiv_1908_10910_c2.pd r σ x) = fun _ => 0 := by
      ext r; rw [OMA.S_arxiv_1908_10910_c2.pd, hz x hx]; rfl
    have h1 : UniAux.Vf hN κ (fun _ => 0) i = 0 := by fin_cases i <;> simp [UniAux.Vf]
    rw [h0, h1, map_zero, map_zero, map_zero]; exact neg_zero
  · push Not at hz
    obtain ⟨x, hx, hne⟩ := hz
    have ha : OMA.S_arxiv_1908_10910_c2.pd 0 σ x ≠ 0 ∨ OMA.S_arxiv_1908_10910_c2.pd 1 σ x ≠ 0 := by
      by_contra! hcon
      apply hne
      ext1 v
      rw [UniAux.lin2]
      change v 0 * OMA.S_arxiv_1908_10910_c2.pd 0 σ x + v 1 * OMA.S_arxiv_1908_10910_c2.pd 1 σ x = 0
      rw [hcon.1, hcon.2]; ring
    have T := UniAux.third_zero (hκ _ _) (UniAux.En_ne hN) ha (fun h k j => by
      apply UniAux.sm_ext
      intro y
      have h1 := hL x hx y.1 y.2 j k h
      have hNpos := hN.pos y.1 y.2
      have hpd : ∀ i, OMA.S_arxiv_1908_10910_c2.pd i (fun v => Real.exp (σ x) * N v) y.1 * N y.1 =
          Real.exp (σ x) * (UniAux.dd i (UniAux.En hN)).1 y := by
        intro i
        have hd : DifferentiableAt ℝ N y.1 := UniAux.dfa hN.smooth y.2
        rw [UniAux.pd_cmul, UniAux.dd, UniAux.der_val _ _ (UniAux.En_eq hN)]
        have : HasFDerivAt (fun v => N v ^ 2 / 2) (N y.1 • fderiv ℝ N y.1) y.1 := by
          have := (hd.hasFDerivAt.pow 2).mul_const (1 / 2 : ℝ)
          have e : (fun v => N v ^ 2 / 2) = fun v => N v ^ 2 * (1 / 2) := by ext v; ring
          rw [e]
          refine this.congr_fderiv ?_
          ext1 v
          simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]
          push_cast; ring
        rw [this.fderiv, OMA.S_arxiv_1908_10910_c2.pd]; simp; ring
      rw [OMA.S_arxiv_1908_10910_c2.landsbergTensor] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left (by
        have := Real.exp_pos (σ x)
        have : 0 < Real.exp (σ x) * N y.1 := by positivity
        intro h3
        nlinarith)
      rw [Fin.sum_univ_two, UniAux.berwald_val hN hκ (hσ' x hx), UniAux.berwald_val hN hκ (hσ' x hx)] at h2
      have p0 := hpd 0
      have p1 := hpd 1
      have h3 : Real.exp (σ x) * ((UniAux.dd 0 (UniAux.En hN)).1 y * (UniAux.dd h (UniAux.dd k (UniAux.dd j
          (UniAux.Vf hN κ (fun r => OMA.S_arxiv_1908_10910_c2.pd r σ x) 0)))).1 y +
          (UniAux.dd 1 (UniAux.En hN)).1 y * (UniAux.dd h (UniAux.dd k (UniAux.dd j
          (UniAux.Vf hN κ (fun r => OMA.S_arxiv_1908_10910_c2.pd r σ x) 1)))).1 y) = 0 := by
        linear_combination (-(N y.1)) * h2 - (UniAux.dd h (UniAux.dd k (UniAux.dd j
          (UniAux.Vf hN κ (fun r => OMA.S_arxiv_1908_10910_c2.pd r σ x) 0)))).1 y * p0 -
          (UniAux.dd h (UniAux.dd k (UniAux.dd j
          (UniAux.Vf hN κ (fun r => OMA.S_arxiv_1908_10910_c2.pd r σ x) 1)))).1 y * p1
      exact (mul_eq_zero.1 h3).resolve_left (Real.exp_pos _).ne')
    have D := hκ 0 0
    have hκ0 : ∀ i, UniAux.dd i κ = 0 := by
      intro i
      rw [D.der_kappa, pow_two (UniAux.dd 1 (UniAux.dd 0 _)), map_sub, Derivation.leibniz, Derivation.leibniz, T, T, T]
      simp
    refine ⟨fun x hx y hy i j k h => ?_, Or.inr ?_⟩
    · rw [UniAux.berwald_val hN hκ (hσ' x hx) i j k h ⟨y, hy⟩]
      have hM : ∀ M : UniAux.Sm, (∀ i, UniAux.dd i M = 0) →
          UniAux.dd h (UniAux.dd k (UniAux.dd j (UniAux.En hN * κ * M))) = 0 := by
        intro M hM
        simp only [Derivation.leibniz, smul_eq_mul, hM, hκ0, mul_zero, zero_add, map_add, add_zero, T]
      have : UniAux.dd h (UniAux.dd k (UniAux.dd j
          (UniAux.Vf hN κ (fun r => OMA.S_arxiv_1908_10910_c2.pd r σ x) i))) = 0 := by
        fin_cases i
        · exact hM _ fun i => by
            simp only [map_add, map_neg, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, T]; simp
        · exact hM _ fun i => by
            simp only [map_add, map_neg, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, T]; simp
      rw [this]; exact neg_zero
    · have hb : (Pi.single 0 1 : Fin 2 → ℝ) ∈ UniAux.Om := by
        intro h0
        have := congrFun h0 0
        simp at this
      refine ⟨Matrix.of fun i j => (UniAux.dd i (UniAux.dd j (UniAux.En hN))).1 ⟨_, hb⟩, fun y hy => ?_⟩
      have hc : ∀ i j, (UniAux.dd i (UniAux.dd j (UniAux.En hN))).1 ⟨_, hb⟩ =
          (UniAux.dd i (UniAux.dd j (UniAux.En hN))).1 ⟨y, hy⟩ := fun i j =>
        UniAux.const_of (T _ _ _) (T _ _ _) _ _
      simp only [Matrix.of_apply, hc, Fin.sum_univ_two]
      have e0 := congrFun (congrArg Subtype.val D.e0) ⟨y, hy⟩
      have e1 := congrFun (congrArg Subtype.val D.e1) ⟨y, hy⟩
      have eu := congrFun (congrArg Subtype.val D.euler) ⟨y, hy⟩
      rw [D.comm]
      change (UniAux.dd 0 (UniAux.En hN)).1 ⟨y, hy⟩ = y 0 * (UniAux.dd 0 (UniAux.dd 0 (UniAux.En hN))).1 ⟨y, hy⟩ +
        y 1 * (UniAux.dd 1 (UniAux.dd 0 (UniAux.En hN))).1 ⟨y, hy⟩ at e0
      change (UniAux.dd 1 (UniAux.En hN)).1 ⟨y, hy⟩ = y 0 * (UniAux.dd 1 (UniAux.dd 0 (UniAux.En hN))).1 ⟨y, hy⟩ +
        y 1 * (UniAux.dd 1 (UniAux.dd 1 (UniAux.En hN))).1 ⟨y, hy⟩ at e1
      change y 0 * (UniAux.dd 0 (UniAux.En hN)).1 ⟨y, hy⟩ + y 1 * (UniAux.dd 1 (UniAux.En hN)).1 ⟨y, hy⟩ =
        2 * (N y ^ 2 / 2) at eu
      linear_combination -eu + y 0 * e0 + y 1 * e1
