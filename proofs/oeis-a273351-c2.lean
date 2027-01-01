import OMAStatements.S_oeis_a273351_c2
import Mathlib

/-
Route. Bargraphs are lists of positive column heights. Count them, and their up steps, from a starting
height b (ub b l, with 0 for a bargraph): T b n is the set of lists with length + ub b l = n. A list
counted from height 1 either has no column of height 1 (it is Q lifted by one, Q counted from 0), or it
is Q lifted by one, a column of height 1, and a rest r counted from 1; the cost adds up exactly. With
E_b and U_b the generating series of T b n and of the up steps, this gives E1 = E0 + X E0 E1,
U1 = U0 + X (U0 E1 + E0 U1), E0 = 1 + X (E1 - 1) and U0 = X (U1 + E1 - 1). Then B = E0 - 1 solves
X B^2 + (X^2 + 2 X - 1) B + X^2 = 0, so 1 - 2 X - X^2 - 2 X B is the square root S of R (both have
constant term 1), and U0 S = B (1 - X - X B) gives U0 = the series of the entry. The first recurrence
is the earlier edition's theorem (its proof is reused). The second follows from a fourth order
differential equation for the series, obtained from the first order equation of the earlier proof,
differentiated three times and combined with polynomial cofactors (found with sympy).
-/

namespace OMA.P_oeis_a273351_c2

open OMA.S_oeis_a273351_c2 PowerSeries

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring



/- The first conjunct is the earlier edition's theorem; this is the proof of @mikkolaaks0 (pull request
292507), after @ivillar (pull request 24915) and PrimordialAA (pull request 127258), kept as it is. -/
theorem rec1_gf : ∀ n : ℕ, 7 ≤ n →
      (13 * (n : ℚ) ^ 2 - 40 * (n : ℚ)) * a n
        + (-55 * (n : ℚ) ^ 2 + 211 * (n : ℚ) - 129) * a (n - 1)
        + (38 * (n : ℚ) ^ 2 - 212 * (n : ℚ) + 255) * a (n - 2)
        + (-6 * (n : ℚ) ^ 2 + 56 * (n : ℚ) - 75) * a (n - 3)
        + (13 * (n : ℚ) ^ 2 - 66 * (n : ℚ) + 3) * a (n - 4)
        + (-3 * (n : ℚ) ^ 2 + 31 * (n : ℚ) - 78) * a (n - 5) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 52 * D (D A) * X - C 220 * D (D A) * X ^ 2 + C 152 * D (D A) * X ^ 3
        - C 24 * D (D A) * X ^ 4 + C 52 * D (D A) * X ^ 5 - C 12 * D (D A) * X ^ 6
        - C 108 * D A + C 184 * D A * X - C 88 * D A * X ^ 2 + C 56 * D A * X ^ 3
        + C 204 * D A * X ^ 4 - C 8 * D A * X ^ 5 + C 108 * A - C 68 * A * X
        + C 156 * A * X ^ 2 - C 212 * A * X ^ 3 + C 8 * A * X ^ 4 =
      -C 112 * X := by
    refine mul_left_cancel₀ (a := (-1 + 9 * X - 27 * X ^ 2 + 29 * X ^ 3 - 10 * X ^ 4 + 18 * X ^ 5 - 22 * X ^ 6 + 2 * X ^ 7
        - 5 * X ^ 8 + 5 * X ^ 9 + X ^ 10 + X ^ 11 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - X - X ^ 2 - X ^ 3)
      (A * (2 - 8 * X + 4 * X ^ 2 + 2 * X ^ 4) - (-1 + 3 * X + 2 * X ^ 2 - 2 * X ^ 3 - X ^ 4 - X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-13 * X + 55 * X ^ 2 - 38 * X ^ 3 + 6 * X ^ 4 - 13 * X ^ 5
      + 3 * X ^ 6) * h2 + (27 - 176 * X + 182 * X ^ 2 - 44 * X ^ 3 + 79 * X ^ 4
      - 28 * X ^ 5) * h
  have c := congrArg (coeff (k + 6)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

lemma dmul (f g : ℚ⟦X⟧) : D (f * g) = D f * g + f * D g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

lemma dnum (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat C]; exact derivative_C

lemma dXp (n : ℕ) : D (X ^ n : ℚ⟦X⟧) = (n : ℚ⟦X⟧) * X ^ (n - 1) := by
  rw [derivative_pow, derivative_X, mul_one]

noncomputable def p0 : ℚ⟦X⟧ :=
  -4 + 24 * X - 52 * X ^ 2 + 40 * X ^ 3 + 80 * X ^ 4 - 88 * X ^ 5 + 16 * X ^ 6 - 40 * X ^ 7 + 20 * X ^ 8 + 4 * X ^ 10

noncomputable def p0d1 : ℚ⟦X⟧ :=
  24 - 104 * X + 120 * X ^ 2 + 320 * X ^ 3 - 440 * X ^ 4 + 96 * X ^ 5 - 280 * X ^ 6 + 160 * X ^ 7 + 40 * X ^ 9

noncomputable def p0d2 : ℚ⟦X⟧ :=
  -104 + 240 * X + 960 * X ^ 2 - 1760 * X ^ 3 + 480 * X ^ 4 - 1680 * X ^ 5 + 1120 * X ^ 6 + 360 * X ^ 8

noncomputable def p0d3 : ℚ⟦X⟧ :=
  240 + 1920 * X - 5280 * X ^ 2 + 1920 * X ^ 3 - 8400 * X ^ 4 + 6720 * X ^ 5 + 2880 * X ^ 7

noncomputable def p1 : ℚ⟦X⟧ :=
  4 - 36 * X + 108 * X ^ 2 - 116 * X ^ 3 + 40 * X ^ 4 - 72 * X ^ 5 + 88 * X ^ 6 - 8 * X ^ 7 + 20 * X ^ 8 - 20 * X ^ 9 - 4 * X ^ 10 - 4 * X ^ 11

noncomputable def p1d1 : ℚ⟦X⟧ :=
  -36 + 216 * X - 348 * X ^ 2 + 160 * X ^ 3 - 360 * X ^ 4 + 528 * X ^ 5 - 56 * X ^ 6 + 160 * X ^ 7 - 180 * X ^ 8 - 40 * X ^ 9 - 44 * X ^ 10

noncomputable def p1d2 : ℚ⟦X⟧ :=
  216 - 696 * X + 480 * X ^ 2 - 1440 * X ^ 3 + 2640 * X ^ 4 - 336 * X ^ 5 + 1120 * X ^ 6 - 1440 * X ^ 7 - 360 * X ^ 8 - 440 * X ^ 9

noncomputable def p1d3 : ℚ⟦X⟧ :=
  -696 + 960 * X - 4320 * X ^ 2 + 10560 * X ^ 3 - 1680 * X ^ 4 + 6720 * X ^ 5 - 10080 * X ^ 6 - 2880 * X ^ 7 - 3960 * X ^ 8

noncomputable def pi : ℚ⟦X⟧ :=
  -8 * X + 40 * X ^ 2 - 64 * X ^ 3 + 80 * X ^ 4 - 40 * X ^ 5 + 8 * X ^ 6 - 16 * X ^ 7

noncomputable def pid1 : ℚ⟦X⟧ :=
  -8 + 80 * X - 192 * X ^ 2 + 320 * X ^ 3 - 200 * X ^ 4 + 48 * X ^ 5 - 112 * X ^ 6

noncomputable def pid2 : ℚ⟦X⟧ :=
  80 - 384 * X + 960 * X ^ 2 - 800 * X ^ 3 + 240 * X ^ 4 - 672 * X ^ 5

noncomputable def pid3 : ℚ⟦X⟧ :=
  -384 + 1920 * X - 2400 * X ^ 2 + 960 * X ^ 3 - 3360 * X ^ 4

noncomputable def l0 : ℚ⟦X⟧ :=
  2 + X + 4 * X ^ 2 - 18 * X ^ 3

noncomputable def l1 : ℚ⟦X⟧ :=
  -2 - 3 * X - 5 * X ^ 2 + 14 * X ^ 3 + 18 * X ^ 4

noncomputable def l2 : ℚ⟦X⟧ :=
  2 * X + 2 * X ^ 2 + 7 * X ^ 3 + 4 * X ^ 4 + 41 * X ^ 5

noncomputable def l3 : ℚ⟦X⟧ :=
  -X ^ 2 - 10 * X ^ 3 + 12 * X ^ 4 + 13 * X ^ 6

noncomputable def l4 : ℚ⟦X⟧ :=
  X ^ 3 - 4 * X ^ 4 + 2 * X ^ 5 + X ^ 7

noncomputable def mm : ℚ⟦X⟧ :=
  -4 + 76 * X - 608 * X ^ 2 + 2648 * X ^ 3 - 6792 * X ^ 4 + 10576 * X ^ 5 - 11216 * X ^ 6 + 12760 * X ^ 7 - 17452 * X ^ 8 + 16076 * X ^ 9 - 10624 * X ^ 10 + 12592 * X ^ 11 - 11568 * X ^ 12 + 4544 * X ^ 13 - 5088 * X ^ 14 + 4848 * X ^ 15 - 732 * X ^ 16 + 1380 * X ^ 17 - 1184 * X ^ 18 - 136 * X ^ 19 - 328 * X ^ 20 + 112 * X ^ 21 + 48 * X ^ 22 + 56 * X ^ 23 + 12 * X ^ 24 + 4 * X ^ 25

noncomputable def c0 : ℚ⟦X⟧ :=
  2 - 37 * X + 289 * X ^ 2 - 1437 * X ^ 3 + 3423 * X ^ 4 - 2833 * X ^ 5 + 1081 * X ^ 6 - 5313 * X ^ 7 + 4667 * X ^ 8 + 233 * X ^ 9 + 7459 * X ^ 10 - 6455 * X ^ 11 - 331 * X ^ 12 - 5531 * X ^ 13 + 2171 * X ^ 14 + 725 * X ^ 15 + 2351 * X ^ 16 + 680 * X ^ 17 + 392 * X ^ 18

noncomputable def c1 : ℚ⟦X⟧ :=
  -2 * X + 37 * X ^ 2 - 352 * X ^ 3 + 1572 * X ^ 4 - 3114 * X ^ 5 + 2538 * X ^ 6 - 2672 * X ^ 7 + 6880 * X ^ 8 - 5506 * X ^ 9 + 2336 * X ^ 10 - 7020 * X ^ 11 + 4244 * X ^ 12 - 438 * X ^ 13 + 3726 * X ^ 14 - 760 * X ^ 15 - 88 * X ^ 16 - 988 * X ^ 17 - 253 * X ^ 18 - 140 * X ^ 19

noncomputable def c2 : ℚ⟦X⟧ :=
  X ^ 2 - 28 * X ^ 3 + 231 * X ^ 4 - 832 * X ^ 5 + 1420 * X ^ 6 - 1296 * X ^ 7 + 1680 * X ^ 8 - 2816 * X ^ 9 + 1854 * X ^ 10 - 1000 * X ^ 11 + 2046 * X ^ 12 - 960 * X ^ 13 + 156 * X ^ 14 - 784 * X ^ 15 + 120 * X ^ 16 + 153 * X ^ 18 + 36 * X ^ 19 + 19 * X ^ 20

noncomputable def c3 : ℚ⟦X⟧ :=
  -X ^ 3 + 14 * X ^ 4 - 77 * X ^ 5 + 208 * X ^ 6 - 284 * X ^ 7 + 216 * X ^ 8 - 240 * X ^ 9 + 352 * X ^ 10 - 206 * X ^ 11 + 100 * X ^ 12 - 186 * X ^ 13 + 80 * X ^ 14 - 12 * X ^ 15 + 56 * X ^ 16 - 8 * X ^ 17 - 9 * X ^ 19 - 2 * X ^ 20 - X ^ 21

lemma d_p0d1 : D p0 = p0d1 := by
  unfold p0 p0d1
  simp only [map_add, map_sub, map_neg, dmul, dnum, derivative_X, derivative_one, dXp, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma d_p0d2 : D p0d1 = p0d2 := by
  unfold p0d1 p0d2
  simp only [map_add, map_sub, map_neg, dmul, dnum, derivative_X, derivative_one, dXp, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma d_p0d3 : D p0d2 = p0d3 := by
  unfold p0d2 p0d3
  simp only [map_add, map_sub, map_neg, dmul, dnum, derivative_X, derivative_one, dXp, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma d_p1d1 : D p1 = p1d1 := by
  unfold p1 p1d1
  simp only [map_add, map_sub, map_neg, dmul, dnum, derivative_X, derivative_one, dXp, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma d_p1d2 : D p1d1 = p1d2 := by
  unfold p1d1 p1d2
  simp only [map_add, map_sub, map_neg, dmul, dnum, derivative_X, derivative_one, dXp, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma d_p1d3 : D p1d2 = p1d3 := by
  unfold p1d2 p1d3
  simp only [map_add, map_sub, map_neg, dmul, dnum, derivative_X, derivative_one, dXp, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma d_pid1 : D pi = pid1 := by
  unfold pi pid1
  simp only [map_add, map_sub, map_neg, dmul, dnum, derivative_X, derivative_one, dXp, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma d_pid2 : D pid1 = pid2 := by
  unfold pid1 pid2
  simp only [map_add, map_sub, map_neg, dmul, dnum, derivative_X, derivative_one, dXp, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma d_pid3 : D pid2 = pid3 := by
  unfold pid2 pid3
  simp only [map_add, map_sub, map_neg, dmul, dnum, derivative_X, derivative_one, dXp, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma e1 (A : ℚ⟦X⟧) (hs : S ^ 2 = R)
    (e : A * (2 - 8 * X + 4 * X ^ 2 + 2 * X ^ 4) - (-1 + 3 * X + 2 * X ^ 2 - 2 * X ^ 3 - X ^ 4 - X ^ 5)
      = (1 - X - X ^ 2 - X ^ 3) * S) :
    p1 * D A + p0 * A + pi = 0 := by
  have h := ode S (1 - X - X ^ 2 - X ^ 3) _ e
  simp [hs, R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  unfold p1 p0 pi
  linear_combination h

lemma e2 (A : ℚ⟦X⟧) (h : p1 * D A + p0 * A + pi = 0) : p1d1 * D A + p1 * D (D A) + p0d1 * A + p0 * D A + pid1 = 0 := by
  have h2 := congrArg D h
  simp only [map_add, dmul, map_zero, dnum, zero_mul, zero_add, d_p0d1, d_p0d2, d_p0d3, d_p1d1, d_p1d2, d_p1d3, d_pid1, d_pid2, d_pid3] at h2
  linear_combination h2

lemma e3 (A : ℚ⟦X⟧) (h : p1d1 * D A + p1 * D (D A) + p0d1 * A + p0 * D A + pid1 = 0) : p1d2 * D A + 2 * p1d1 * D (D A) + p1 * D (D (D A)) + p0d2 * A + 2 * p0d1 * D A + p0 * D (D A) + pid2 = 0 := by
  have h2 := congrArg D h
  simp only [map_add, dmul, map_zero, dnum, zero_mul, zero_add, d_p0d1, d_p0d2, d_p0d3, d_p1d1, d_p1d2, d_p1d3, d_pid1, d_pid2, d_pid3] at h2
  linear_combination h2

lemma e4 (A : ℚ⟦X⟧) (h : p1d2 * D A + 2 * p1d1 * D (D A) + p1 * D (D (D A)) + p0d2 * A + 2 * p0d1 * D A + p0 * D (D A) + pid2 = 0) : p1d3 * D A + 3 * p1d2 * D (D A) + 3 * p1d1 * D (D (D A)) + p1 * D (D (D (D A))) + p0d3 * A + 3 * p0d2 * D A + 3 * p0d1 * D (D A) + p0 * D (D (D A)) + pid3 = 0 := by
  have h2 := congrArg D h
  simp only [map_add, dmul, map_zero, dnum, zero_mul, zero_add, d_p0d1, d_p0d2, d_p0d3, d_p1d1, d_p1d2, d_p1d3, d_pid1, d_pid2, d_pid3] at h2
  linear_combination h2

lemma id_A : mm * l0 = c0 * p0 + c1 * p0d1 + c2 * p0d2 + c3 * p0d3 := by
  unfold p0 p0d1 p0d2 p0d3 l0 mm c0 c1 c2 c3
  ring

lemma id_DA : mm * l1 = c0 * p1 + c1 * (p1d1 + p0) + c2 * (p1d2 + 2 * p0d1) + c3 * (p1d3 + 3 * p0d2) := by
  unfold p0 p0d1 p0d2 p1 p1d1 p1d2 p1d3 l1 mm c0 c1 c2 c3
  ring

lemma id_D2A : mm * l2 = c1 * p1 + c2 * (2 * p1d1 + p0) + c3 * (3 * p1d2 + 3 * p0d1) := by
  unfold p0 p0d1 p1 p1d1 p1d2 l2 mm c1 c2 c3
  ring

lemma id_D3A : mm * l3 = c2 * p1 + c3 * (3 * p1d1 + p0) := by
  unfold p0 p1 p1d1 l3 mm c2 c3
  ring

lemma id_D4A : mm * l4 = c3 * p1 := by
  unfold p1 l4 mm c3
  ring

lemma id_C : c0 * pi + c1 * pid1 + c2 * pid2 + c3 * pid3 = 0 := by
  unfold pi pid1 pid2 pid3 c0 c1 c2 c3
  ring

lemma qlem (A : ℚ⟦X⟧) (h1 : p1 * D A + p0 * A + pi = 0) (h2 : p1d1 * D A + p1 * D (D A) + p0d1 * A + p0 * D A + pid1 = 0) (h3 : p1d2 * D A + 2 * p1d1 * D (D A) + p1 * D (D (D A)) + p0d2 * A + 2 * p0d1 * D A + p0 * D (D A) + pid2 = 0) (h4 : p1d3 * D A + 3 * p1d2 * D (D A) + 3 * p1d1 * D (D (D A)) + p1 * D (D (D (D A))) + p0d3 * A + 3 * p0d2 * D A + 3 * p0d1 * D (D A) + p0 * D (D (D A)) + pid3 = 0) :
    l0 * A + l1 * D A + l2 * D (D A) + l3 * D (D (D A)) + l4 * D (D (D (D A))) = 0 := by
  have hm : mm ≠ 0 := by
    refine ne_of_apply_ne constantCoeff ?_
    unfold mm
    simp [map_ofNat]
  refine mul_left_cancel₀ hm ?_
  linear_combination c0 * h1 + c1 * h2 + c2 * h3 + c3 * h4 + A * id_A + D A * id_DA + D (D A) * id_D2A + D (D (D A)) * id_D3A + D (D (D (D A))) * id_D4A - id_C

theorem rec2_gf : ∀ n : ℕ, 6 ≤ n →
    (n : ℚ) * ((n : ℚ) - 3) * ((n : ℚ) - 2) ^ 2 * a n
      - ((n : ℚ) - 3) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) ^ 2 - 6 * (n : ℚ) + 3) * a (n - 1)
      + (2 * (n : ℚ) ^ 4 - 16 * (n : ℚ) ^ 3 + 41 * (n : ℚ) ^ 2 - 36 * (n : ℚ) + 5) * a (n - 2)
      + 2 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 5) * a (n - 3)
      + ((n : ℚ) - 2) * ((n : ℚ) - 5) * ((n : ℚ) - 1) ^ 2 * a (n - 4) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have h1 := e1 A s (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
  have h2 := e2 A h1
  have h3 := e3 A h2
  have h4 := e4 A h3
  have h5 := qlem A h1 h2 h3 h4
  have q : C 2 * A + C 1 * A * X + C 4 * A * X ^ 2 - C 18 * A * X ^ 3 - C 2 * D A - C 3 * D A * X - C 5 * D A * X ^ 2 + C 14 * D A * X ^ 3 + C 18 * D A * X ^ 4 + C 2 * D (D A) * X + C 2 * D (D A) * X ^ 2 + C 7 * D (D A) * X ^ 3 + C 4 * D (D A) * X ^ 4 + C 41 * D (D A) * X ^ 5 - C 1 * D (D (D A)) * X ^ 2 - C 10 * D (D (D A)) * X ^ 3 + C 12 * D (D (D A)) * X ^ 4 + C 13 * D (D (D A)) * X ^ 6 + C 1 * D (D (D (D A))) * X ^ 3 - C 4 * D (D (D (D A))) * X ^ 4 + C 2 * D (D (D (D A))) * X ^ 5 + C 1 * D (D (D (D A))) * X ^ 7 = 0 := by
    unfold l0 l1 l2 l3 l4 at h5
    simp only [map_ofNat, map_one]
    linear_combination h5
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | _ | k
  all_goals simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  all_goals linear_combination c

/-- up steps counted from a starting height `b` -/
def ub : ℕ → List ℕ → ℕ
  | _, [] => 0
  | b, h :: t => (h - b) + ub h t

lemma zip_ub (l : List ℕ) (b : ℕ) :
    (List.zipWith (fun p h => h - p) (b :: l) l).sum = ub b l := by
  induction l generalizing b with
  | nil => simp [ub]
  | cons h t ih => simp [List.zipWith_cons_cons, ub, ih]

lemma upSteps_eq (l : List ℕ) : upSteps l = ub 0 l := zip_ub l 0

lemma mem_box (k0 n : ℕ) (l : List ℕ) :
    l ∈ ((Finset.Icc k0 n).biUnion fun k =>
      (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n).image List.ofFn) ↔
      k0 ≤ l.length ∧ l.length ≤ n ∧ ∀ h ∈ l, 1 ≤ h ∧ h ≤ n := by
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨k, hk, f, hf, rfl⟩
    refine ⟨by simpa using hk.1, by simpa using hk.2, ?_⟩
    intro h hh
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hh
    exact hf i
  · rintro ⟨h1, h2, h3⟩
    exact ⟨l.length, ⟨h1, h2⟩, l.get, fun i => h3 _ (List.get_mem l i), List.ofFn_get l⟩

lemma le_ub (l : List ℕ) (b : ℕ) : ∀ h ∈ l, h ≤ b + ub b l := by
  induction l generalizing b with
  | nil => simp
  | cons x t ih =>
    intro h hh
    simp only [ub]
    rcases List.mem_cons.1 hh with rfl | hh
    · omega
    · have := ih x h hh; omega

def T (b n : ℕ) : Finset (List ℕ) :=
  ((Finset.Icc 0 n).biUnion fun k =>
      (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 n).image List.ofFn).filter
    fun l => l.length + ub b l = n

lemma mem_T (b n : ℕ) (hb : b ≤ 1) (l : List ℕ) :
    l ∈ T b n ↔ (∀ h ∈ l, 1 ≤ h) ∧ l.length + ub b l = n := by
  rw [T, Finset.mem_filter, mem_box]
  constructor
  · rintro ⟨⟨-, -, h⟩, e⟩; exact ⟨fun x hx => (h x hx).1, e⟩
  · rintro ⟨h, e⟩
    refine ⟨⟨Nat.zero_le _, by omega, fun x hx => ⟨h x hx, ?_⟩⟩, e⟩
    have := le_ub l b x hx
    have : 1 ≤ l.length := List.length_pos_of_mem hx
    omega

lemma mem_bargraphs (n : ℕ) (l : List ℕ) :
    l ∈ bargraphs n ↔ l ≠ [] ∧ (∀ h ∈ l, 1 ≤ h) ∧ l.length + ub 0 l = n := by
  rw [bargraphs, Finset.mem_filter, mem_box, semiperimeter, upSteps_eq]
  constructor
  · rintro ⟨⟨h0, -, h⟩, e⟩
    exact ⟨fun h' => by simp [h'] at h0, fun x hx => (h x hx).1, e⟩
  · rintro ⟨hne, h, e⟩
    have : 1 ≤ l.length := List.length_pos_iff.2 hne
    refine ⟨⟨this, by omega, fun x hx => ⟨h x hx, ?_⟩⟩, e⟩
    have := le_ub l 0 x hx
    omega

lemma upTotal_eq (n : ℕ) : (upTotal n : ℚ) = ∑ l ∈ T 0 n, (ub 0 l : ℚ) := by
  rw [upTotal, Nat.cast_sum]
  simp only [upSteps_eq]
  apply Finset.sum_subset
  · intro l hl
    rw [mem_bargraphs] at hl
    rw [mem_T 0 n (by omega)]
    exact hl.2
  · intro l hl hn
    rw [mem_T 0 n (by omega)] at hl
    rw [mem_bargraphs] at hn
    have : l = [] := by
      by_contra h'
      exact hn ⟨h', hl⟩
    subst this; simp [ub]

lemma ub_lift (Q : List ℕ) (b : ℕ) : ub (b + 1) (Q.map (· + 1)) = ub b Q := by
  induction Q generalizing b with
  | nil => simp [ub]
  | cons q t ih => simp only [List.map_cons, ub, ih]; omega

lemma ub_split (Q r : List ℕ) (b : ℕ) (hb : 1 ≤ b) :
    ub b (Q.map (· + 1) ++ 1 :: r) = ub b (Q.map (· + 1)) + ub 1 r := by
  induction Q generalizing b with
  | nil => simp [ub]; omega
  | cons q t ih =>
    simp only [List.map_cons, List.cons_append, ub]
    rw [ih (q + 1) (by omega)]; omega

lemma ub_cons_one (l : List ℕ) (hl : ∀ h ∈ l, 1 ≤ h) (hne : l ≠ []) : ub 0 l = ub 1 l + 1 := by
  obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have := hl h (by simp)
  simp only [ub]; omega

def splitOne : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | h :: t => if h = 1 then ([], t) else ((h - 1) :: (splitOne t).1, (splitOne t).2)

lemma split_inv (r : List ℕ) (hr : ∀ h ∈ r, 1 ≤ h) (h1 : 1 ∈ r) :
    (splitOne r).1.map (· + 1) ++ 1 :: (splitOne r).2 = r := by
  induction r with
  | nil => simp at h1
  | cons h t ih =>
    by_cases e : h = 1
    · subst e; simp [splitOne]
    · have h1' : 1 ∈ t := by
        rcases List.mem_cons.1 h1 with h' | h'
        · exact absurd h'.symm e
        · exact h'
      have hh := hr h (by simp)
      simp only [splitOne, e, if_false, List.map_cons, List.cons_append]
      rw [ih (fun x hx => hr x (by simp [hx])) h1']
      congr 1; omega

lemma split_pos (r : List ℕ) (hr : ∀ h ∈ r, 1 ≤ h) :
    (∀ h ∈ (splitOne r).1, 1 ≤ h) ∧ ∀ h ∈ (splitOne r).2, 1 ≤ h := by
  induction r with
  | nil => simp [splitOne]
  | cons h t ih =>
    have ih' := ih (fun x hx => hr x (by simp [hx]))
    by_cases e : h = 1
    · simp only [splitOne, e, if_true]
      exact ⟨by simp, fun x hx => hr x (by simp [hx])⟩
    · have hh := hr h (by simp)
      simp only [splitOne, e, if_false]
      refine ⟨?_, ih'.2⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact ih'.1 x hx

lemma split_lift (Q r : List ℕ) (hQ : ∀ h ∈ Q, 1 ≤ h) :
    splitOne (Q.map (· + 1) ++ 1 :: r) = (Q, r) := by
  induction Q with
  | nil => simp [splitOne]
  | cons q t ih =>
    have hq := hQ q (by simp)
    have hq' : q + 1 ≠ 1 := by omega
    simp only [List.map_cons, List.cons_append, splitOne, hq', if_false]
    rw [ih (fun x hx => hQ x (by simp [hx]))]
    simp

lemma decomp (f : List ℕ → ℚ) (n : ℕ) :
    ∑ r ∈ T 1 (n + 1), f r = ∑ Q ∈ T 0 (n + 1), f (Q.map (· + 1)) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ Q ∈ T 0 p.1, ∑ r ∈ T 1 p.2, f (Q.map (· + 1) ++ 1 :: r) := by
  rw [← Finset.sum_filter_add_sum_filter_not (T 1 (n + 1)) (fun r => 1 ∈ r), add_comm]
  congr 1
  · symm
    apply Finset.sum_nbij' (fun Q => Q.map (· + 1)) (fun r => r.map (· - 1))
    · intro Q hQ
      rw [mem_T 0 _ (by omega)] at hQ
      rw [Finset.mem_filter, mem_T 1 _ le_rfl]
      refine ⟨⟨by simp, ?_⟩, ?_⟩
      · rw [List.length_map, ub_lift]; exact hQ.2
      · simp only [List.mem_map, not_exists, not_and]
        intro x hx; have := hQ.1 x hx; omega
    · intro r hr
      rw [Finset.mem_filter, mem_T 1 _ le_rfl] at hr
      rw [mem_T 0 _ (by omega)]
      have hr2 : ∀ h ∈ r, 2 ≤ h := by
        intro h hh
        have := hr.1.1 h hh
        have : h ≠ 1 := fun e => hr.2 (e ▸ hh)
        omega
      have hmm : (r.map (· - 1)).map (· + 1) = r := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id r]
        apply List.map_congr_left
        intro x hx; have := hr2 x hx; simp; omega
      refine ⟨?_, ?_⟩
      · simp only [List.mem_map]
        rintro h ⟨x, hx, rfl⟩; have := hr2 x hx; omega
      · rw [← hr.1.2, ← hmm, ub_lift, List.length_map, List.length_map, hmm]
    · intro Q _
      simp [List.map_map, Function.comp_def]
    · intro r hr
      rw [Finset.mem_filter, mem_T 1 _ le_rfl] at hr
      rw [List.map_map]
      conv_rhs => rw [← List.map_id r]
      apply List.map_congr_left
      intro x hx; have := hr.1.1 x hx; simp; omega
    · intro Q _; rfl
  · simp_rw [← Finset.sum_product' (f := fun (Q r : List ℕ) => f (Q.map (· + 1) ++ 1 :: r))]
    rw [Finset.sum_sigma']
    symm
    apply Finset.sum_nbij' (fun x => x.2.1.map (· + 1) ++ 1 :: x.2.2)
      (fun r => ⟨((splitOne r).1.length + ub 0 (splitOne r).1,
        (splitOne r).2.length + ub 1 (splitOne r).2), ((splitOne r).1, (splitOne r).2)⟩)
    · rintro ⟨⟨i, j⟩, ⟨Q, r⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [mem_T 0 _ (by omega), mem_T 1 _ le_rfl] at hx
      rw [Finset.mem_filter, mem_T 1 _ le_rfl]
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · intro h hh
        simp only [List.mem_append, List.mem_map, List.mem_cons] at hh
        rcases hh with ⟨x, hx', rfl⟩ | rfl | hh
        · have := hx.2.1.1 x hx'; omega
        · exact le_rfl
        · exact hx.2.2.1 h hh
      · rw [ub_split _ _ _ le_rfl, ub_lift]
        simp only [List.length_append, List.length_map, List.length_cons]
        omega
    · intro r hr
      rw [Finset.mem_filter, mem_T 1 _ le_rfl] at hr
      have hp := split_pos r hr.1.1
      have hi := split_inv r hr.1.1 hr.2
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
      rw [mem_T 0 _ (by omega), mem_T 1 _ le_rfl]
      refine ⟨?_, ⟨hp.1, rfl⟩, ⟨hp.2, rfl⟩⟩
      have e := hr.1.2
      rw [← hi, ub_split _ _ _ le_rfl, ub_lift] at e
      simp only [List.length_append, List.length_map, List.length_cons] at e
      omega
    · rintro ⟨⟨i, j⟩, ⟨Q, r⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [mem_T 0 _ (by omega), mem_T 1 _ le_rfl] at hx
      simp only [split_lift Q r hx.2.1.1]
      rw [hx.2.1.2, hx.2.2.2]
    · intro r hr
      rw [Finset.mem_filter, mem_T 1 _ le_rfl] at hr
      exact split_inv r hr.1.1 hr.2
    · intro x _; rfl


lemma T_zero (b : ℕ) (hb : b ≤ 1) : T b 0 = {[]} := by
  ext l
  rw [mem_T b 0 hb, Finset.mem_singleton]
  constructor
  · rintro ⟨-, e⟩; exact List.length_eq_zero_iff.1 (by omega)
  · rintro rfl; simp [ub]

lemma T0_one : T 0 1 = ∅ := by
  ext l
  rw [mem_T 0 1 (by omega)]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hl e
  rcases l with _ | ⟨h, t⟩
  · simp [ub] at e
  · have := hl h (by simp)
    simp only [ub, List.length_cons] at e
    omega

lemma T0_succ (n : ℕ) : T 0 (n + 2) = T 1 (n + 1) := by
  ext l
  rw [mem_T 0 _ (by omega), mem_T 1 _ le_rfl]
  constructor
  · rintro ⟨hl, e⟩
    refine ⟨hl, ?_⟩
    rcases l with _ | ⟨h, t⟩
    · simp [ub] at e
    · rw [ub_cons_one _ hl (by simp)] at e; omega
  · rintro ⟨hl, e⟩
    refine ⟨hl, ?_⟩
    rcases l with _ | ⟨h, t⟩
    · simp [ub] at e
    · rw [ub_cons_one _ hl (by simp)]; omega

lemma ub_lift1 (Q : List ℕ) : ub 1 (Q.map (· + 1)) = ub 0 Q := ub_lift Q 0

noncomputable def E0 : ℚ⟦X⟧ := mk fun n => ((T 0 n).card : ℚ)
noncomputable def E1 : ℚ⟦X⟧ := mk fun n => ((T 1 n).card : ℚ)
noncomputable def U0 : ℚ⟦X⟧ := mk fun n => ∑ l ∈ T 0 n, (ub 0 l : ℚ)
noncomputable def U1 : ℚ⟦X⟧ := mk fun n => ∑ l ∈ T 1 n, (ub 1 l : ℚ)

lemma I1 : E1 = E0 + X * (E0 * E1) := by
  ext n
  rcases n with _ | n
  · simp [E0, E1, T_zero]
  · have h := decomp (fun _ => 1) n
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [map_add, coeff_succ_X_mul, coeff_mul]
    simpa [E0, E1] using h

lemma I2 : U1 = U0 + X * (U0 * E1 + E0 * U1) := by
  ext n
  rcases n with _ | n
  · simp [U0, U1, T_zero, ub]
  · have h := decomp (fun r => (ub 1 r : ℚ)) n
    have h2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ Q ∈ T 0 p.1, ∑ r ∈ T 1 p.2, (ub 1 (Q.map (· + 1) ++ 1 :: r) : ℚ)
          = (∑ Q ∈ T 0 p.1, (ub 0 Q : ℚ)) * (T 1 p.2).card
            + (T 0 p.1).card * ∑ r ∈ T 1 p.2, (ub 1 r : ℚ) := by
      intro p _
      simp only [ub_split _ _ _ le_rfl, ub_lift1, Nat.cast_add, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro x _; ring
    rw [Finset.sum_congr rfl h2] at h
    simp only [ub_lift1] at h
    rw [map_add, coeff_succ_X_mul, map_add, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
    simpa [E0, E1, U0, U1] using h

lemma I3 : E0 = 1 + X * (E1 - 1) := by
  ext n
  rcases n with _ | _ | n
  · simp [E0, T_zero]
  · simp [E0, E1, T0_one, T_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp [E0, E1, T0_succ]

lemma I4 : U0 = X * (U1 + E1 - 1) := by
  ext n
  rcases n with _ | _ | n
  · simp [U0, T_zero, ub]
  · simp [U0, U1, E1, T0_one, T_zero, ub]
  · rw [coeff_succ_X_mul]
    simp only [U0, U1, E1, coeff_mk, map_sub, map_add, T0_succ]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
    simp only [coeff_one, Nat.add_one_ne_zero, if_false, sub_zero, Nat.cast_one]
    apply Finset.sum_congr rfl
    intro l hl
    rw [mem_T 1 _ le_rfl] at hl
    have hne : l ≠ [] := by rintro rfl; simp [ub] at hl
    rw [ub_cons_one l hl.1 hne]; push_cast; ring



lemma cS : constantCoeff S = 1 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have h0 := constantCoeff_subst_eq_zero (a := R - 1)
    (by change PowerSeries.constantCoeff (R - 1) = 0; simp [R])
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp [binomialSeries_constantCoeff])
  have h1 : S - 1 = (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) := by
    rw [S, ← coe_substAlgHom u, map_sub, map_one]
  have h2 : constantCoeff (S - 1) = 0 := by rw [h1]; exact h0
  simpa [sub_eq_zero] using h2

lemma alg (E0 E1 U0 U1 : ℚ⟦X⟧) (I1 : E1 = E0 + X * (E0 * E1))
    (I2 : U1 = U0 + X * (U0 * E1 + E0 * U1)) (I3 : E0 = 1 + X * (E1 - 1))
    (I4 : U0 = X * (U1 + E1 - 1)) :
    U0 = (-1 + 3 * X + 2 * X ^ 2 - 2 * X ^ 3 - X ^ 4 - X ^ 5 + (1 - X - X ^ 2 - X ^ 3) * S)
      * (2 - 8 * X + 4 * X ^ 2 + 2 * X ^ 4 : PowerSeries ℚ)⁻¹ := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  have two : (2 : ℚ⟦X⟧) ≠ 0 := ne_of_apply_ne constantCoeff (by simp [map_ofNat])
  have hQd : X * (E0 - 1) ^ 2 + (X ^ 2 + 2 * X - 1) * (E0 - 1) + X ^ 2 = 0 := by
    linear_combination (-X) * I1 + (E0 * X - 1) * I3
  have hT : (1 - 2 * X - X ^ 2 - 2 * X * (E0 - 1)) ^ 2 = R := by
    unfold R; linear_combination 4 * X * hQd
  have cE0 : constantCoeff E0 = 1 := by
    have := congrArg constantCoeff I3; simpa using this
  have hTS : 1 - 2 * X - X ^ 2 - 2 * X * (E0 - 1) = S := by
    have h0 : (1 - 2 * X - X ^ 2 - 2 * X * (E0 - 1) - S) * (1 - 2 * X - X ^ 2 - 2 * X * (E0 - 1) + S)
        = 0 := by linear_combination hT - s
    have hne : 1 - 2 * X - X ^ 2 - 2 * X * (E0 - 1) + S ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      simp [cS, cE0] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hne)
  have hUS : U0 * S = (E0 - 1) * (1 - X - X * (E0 - 1)) := by
    rw [← hTS]
    refine mul_left_cancel₀ two ?_
    linear_combination (4*E0*U1*X^2 + 2*E0*U1*X - 2*E0*X + 4*E1*U0*X^2 + 2*E1*U0*X + 2*E1*X^2 + 2*E1*X + 4*U0*X - 2*U1*X - 2*U1 - 2*X^2) * I1 + (-4*E0*E1*X^2 - 2*E0*E1*X - 4*E1*X^2 + 2*E1*X + 2*E1 + 4*X^2 - 2) * I2 + (-2*E0*E1*X^2 + 4*E0*U1*X^2 + 2*E0*U1*X + 2*E1^2*X^2 + 4*E1^2*X + 4*E1*U0*X^2 - 4*E1*U0 + 2*E1*U1*X^2 + 4*E1*U1*X + 2*U1*X^2 - 2*U1*X - 2*U1 - 2*X^2 - 2*X - 2) * I3 + (4*E0*E1 - 2*E1^2*X^2 - 4*E1^2*X - 2*E1 + 2*X^2) * I4
  have hXS : X ^ 2 * S ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ X_ne_zero) ?_
    intro h; have := congrArg constantCoeff h; simp [cS] at this
  have hD : constantCoeff (2 - 8 * X + 4 * X ^ 2 + 2 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
    simp [map_ofNat]
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hD]
  refine mul_right_cancel₀ hXS ?_
  refine mul_left_cancel₀ two ?_
  unfold R at s
  linear_combination (4*S^2*X^2) * hUS + (-2*S^2*X^3 - 2*S^2*X^2) * hTS + (-4*S*U0*X^2 - 2*S*X^3 - 2*S*X^2) * s + (-4*S^2*X^2) * hQd

lemma bridge (n : ℕ) : (upTotal n : ℚ) = a n := by
  rw [upTotal_eq, a, ← alg E0 E1 U0 U1 I1 I2 I3 I4, U0, coeff_mk]

end OMA.P_oeis_a273351_c2

open OMA.S_oeis_a273351_c2 OMA.P_oeis_a273351_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a273351_c2.main := by
  refine ⟨rec1_gf, bridge, ?_, ?_⟩
  · intro n hn
    simp only [bridge]
    linear_combination rec1_gf n hn
  · intro n hn
    simp only [bridge]
    exact rec2_gf n hn
