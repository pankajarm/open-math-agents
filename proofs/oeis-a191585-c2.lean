import OMAStatements.S_oeis_a191585_c2
import Mathlib

/-! Proof of oeis-a191585-c2. Part (i) is the proof on upstream main by @mikkolaaks0 (PR #292501),
copied with renamed namespaces. Part (ii) is a residue-free Lagrange inversion for the substitution
t = x(1-x), whose inverse series is the Catalan-type series (1 - sqrt(1-4t))/2. Part (iii) comes
from the first-order differential equation of the generating function (the lemma ode of the former
proof, used without the second differentiation).
-/

open PowerSeries

namespace A191585C2

/-- Coefficient identity behind Lagrange inversion (no residues). -/
lemma key_coeff (Q R : ℚ⟦X⟧) (hRQ : R * Q = 1) (i j : ℕ) :
    coeff (i + j) (R ^ (i + j + 1) * (X * Q) ^ i * d⁄dX ℚ (X * Q)) =
      if j = 0 then 1 else 0 := by
  have hD : d⁄dX ℚ (X * Q) = Q + X * d⁄dX ℚ Q := by
    rw [Derivation.leibniz]; simp; ring
  have h1 : R ^ (i + j + 1) * (X * Q) ^ i * d⁄dX ℚ (X * Q) =
      X ^ i * (R ^ j * (R * Q) + X * (R ^ (j + 1) * d⁄dX ℚ Q)) * (R * Q) ^ i := by
    rw [hD]; ring
  rw [h1, hRQ, one_pow, mul_one, mul_one, coeff_X_pow_mul']
  simp only [le_add_iff_nonneg_right, zero_le, if_true, Nat.add_sub_cancel_left]
  have hR' : d⁄dX ℚ R = -(R ^ 2 * d⁄dX ℚ Q) := by
    have h := congrArg (d⁄dX ℚ) hRQ
    rw [Derivation.leibniz, derivative_one] at h
    simp only [smul_eq_mul] at h
    linear_combination R * h - (d⁄dX ℚ R) * hRQ
  rcases j with _ | j
  · simp [coeff_zero_eq_constantCoeff]
  · simp only [Nat.add_one_ne_zero, if_false, map_add]
    have hpow : d⁄dX ℚ (R ^ (j + 1)) = -((j + 1 : ℚ⟦X⟧) * (R ^ (j + 2) * d⁄dX ℚ Q)) := by
      rw [derivative_pow, hR']; simp; ring
    have hc : coeff (j + 1) (X * (R ^ (j + 1 + 1) * d⁄dX ℚ Q)) * ((j : ℚ) + 1) =
        - coeff (j + 1) (R ^ (j + 1)) * ((j : ℚ) + 1) := by
      rw [coeff_succ_X_mul]
      have h2 := congrArg (coeff j) hpow
      rw [coeff_derivative] at h2
      have h3 : ((j + 1 : ℚ⟦X⟧) * (R ^ (j + 2) * d⁄dX ℚ Q)) =
          C ((j : ℚ) + 1) * (R ^ (j + 2) * d⁄dX ℚ Q) := by simp
      rw [h3, map_neg, coeff_C_mul] at h2
      linear_combination h2
    have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
    have := mul_right_cancel₀ hj hc
    rw [this]; ring

/-- Lagrange extraction: for t = X * Q with R * Q = 1, the coefficient n of
R^(n+1) * B(t) * t' is the coefficient n of B. -/
lemma extract (Q R B : ℚ⟦X⟧) (hRQ : R * Q = 1) (n : ℕ) :
    coeff n (R ^ (n + 1) * (B.subst (X * Q) * d⁄dX ℚ (X * Q))) = coeff n B := by
  have hF : HasSubst (X * Q) := HasSubst.of_constantCoeff_zero' (by simp)
  obtain ⟨W, hW⟩ : X ^ (n + 1) ∣ B - (trunc (n + 1) B : ℚ⟦X⟧) := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp [coeff_trunc, hm]
  have hDe : B = (trunc (n + 1) B : ℚ⟦X⟧) + X ^ (n + 1) * W := by
    rw [← hW]; ring
  have hsub : B.subst (X * Q) = (∑ i ∈ Finset.range (n + 1), C (coeff i B) * (X * Q) ^ i)
      + (X * Q) ^ (n + 1) * W.subst (X * Q) := by
    conv_lhs => rw [hDe]
    rw [subst_add hF, subst_mul hF, subst_pow hF, subst_X hF, subst_coe hF,
      Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt B n)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_trunc, if_pos (Finset.mem_range.mp hi), Algebra.smul_def]
    rfl
  rw [hsub]
  have e1 : R ^ (n + 1) * ((∑ i ∈ Finset.range (n + 1), C (coeff i B) * (X * Q) ^ i
      + (X * Q) ^ (n + 1) * W.subst (X * Q)) * d⁄dX ℚ (X * Q)) =
      (∑ i ∈ Finset.range (n + 1), C (coeff i B) *
        (R ^ (n + 1) * (X * Q) ^ i * d⁄dX ℚ (X * Q)))
      + X ^ (n + 1) * (R ^ (n + 1) * Q ^ (n + 1) * W.subst (X * Q) * d⁄dX ℚ (X * Q)) := by
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  rw [e1, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero, map_sum]
  rw [Finset.sum_eq_single n]
  · rw [coeff_C_mul]
    have := key_coeff Q R hRQ n 0
    simp only [add_zero, if_true] at this
    rw [this, mul_one]
  · intro i hi hin
    have hi' : i < n := by have := Finset.mem_range.mp hi; omega
    rw [coeff_C_mul]
    have := key_coeff Q R hRQ i (n - i)
    rw [show i + (n - i) = n by omega, if_neg (by omega)] at this
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end A191585C2

namespace A191585C2

open OMA.S_oeis_a191585_c2

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

lemma s_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  have h : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
      = 1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) := by ring
  rw [S, h, subst_add hs]
  have h1 : (1 : PowerSeries ℚ).subst (R - 1) = 1 := by
    rw [← map_one (C (R := ℚ)), subst_C]; rfl
  rw [h1, map_add, map_one]
  have h0 : constantCoeff (R - 1) = 0 := by simp [R]
  have h2 := constantCoeff_subst_eq_zero (a := R - 1) h0
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  have : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1)) = 0 := h2
  rw [this, add_zero]

/-- Part (i): the former proof (PR #292501), copied. -/
theorem part1 : ∀ n : ℕ, 3 ≤ n →
    (2 * (n : ℚ) ^ 2 + 6 * (n : ℚ)) * a n + (-14 * (n : ℚ) ^ 2 - 38 * (n : ℚ) + 48) * a (n - 1)
      + (15 * (n : ℚ) ^ 2 + 33 * (n : ℚ) - 144) * a (n - 2)
      + (36 * (n : ℚ) ^ 2 + 90 * (n : ℚ) - 216) * a (n - 3) = 0 := by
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
  have q :
      C 8 * D (D A) * X - C 56 * D (D A) * X ^ 2 + C 60 * D (D A) * X ^ 3
        + C 144 * D (D A) * X ^ 4 + C 32 * D A - C 320 * D A * X + C 432 * D A * X ^ 2
        + C 1368 * D A * X ^ 3 - C 16 * A - C 72 * A * X + C 1512 * A * X ^ 2 =
      C 16 + C 72 * X := by
    refine mul_left_cancel₀ (a := (-2 + 25 * X - 104 * X ^ 2 + 144 * X ^ 3 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (2 - 9 * X)
      (A * (4 - 28 * X + 30 * X ^ 2 + 72 * X ^ 3) - (2 - 11 * X + 12 * X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    have h2 := congrArg D h
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-X + 4 * X ^ 2) * h2 + (-4 + 12 * X) * h
  have c := congrArg (coeff (k + 2)) q
  rcases k with _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c

/-- Part (ii): the central coefficients T(2n, n) of the Riordan matrix are the coefficients
of the generating function. -/
theorem part2 (n : ℕ) : T (2 * n) n = a n := by
  have hu : HasSubst (X * (1 - X) : ℚ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have i1 : (1 - X : ℚ⟦X⟧)⁻¹ * (1 - X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  have i2 : (1 - 2 * X : ℚ⟦X⟧)⁻¹ * (1 - 2 * X) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [map_ofNat])
  have i3 : riordanD * (1 - 3 * X ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [map_ofNat])
  have i4 : (4 - 28 * X + 30 * X ^ 2 + 72 * X ^ 3 : ℚ⟦X⟧)⁻¹ *
      (4 - 28 * X + 30 * X ^ 2 + 72 * X ^ 3) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [map_ofNat])
  obtain ⟨G, hG⟩ : ∃ G : ℚ⟦X⟧, G = (2 - 11 * X + 12 * X ^ 2 + (2 - 9 * X) * S)
      * (4 - 28 * X + 30 * X ^ 2 + 72 * X ^ 3 : PowerSeries ℚ)⁻¹ := ⟨_, rfl⟩
  have hT : T (2 * n) n = coeff n (riordanD * (1 - X : ℚ⟦X⟧)⁻¹ ^ n) := by
    rw [T, riordanH, mul_pow, show 2 * n = n + n by ring,
      show riordanD * (X ^ n * (1 - X : ℚ⟦X⟧)⁻¹ ^ n)
        = X ^ n * (riordanD * (1 - X : ℚ⟦X⟧)⁻¹ ^ n) by ring, coeff_X_pow_mul]
  -- the square root after the substitution t = x(1-x) is 1 - 2x
  have hSq : (S.subst (X * (1 - X) : ℚ⟦X⟧)) ^ 2 = (1 - 2 * X) ^ 2 := by
    rw [← coe_substAlgHom hu, ← map_pow, s_sq, R]
    simp only [map_sub, map_one, map_mul, map_ofNat, substAlgHom_X]
    ring
  have hc : constantCoeff (S.subst (X * (1 - X) : ℚ⟦X⟧)) = 1 := by
    have e : S = 1 + (S - 1) := by ring
    rw [e, subst_add hu]
    have h1 : (1 : PowerSeries ℚ).subst (X * (1 - X) : ℚ⟦X⟧) = 1 := by
      rw [← map_one (C (R := ℚ)), subst_C]; rfl
    rw [h1, map_add, map_one]
    have h0 : constantCoeff (X * (1 - X) : ℚ⟦X⟧) = 0 := by simp
    have h2 := constantCoeff_subst_eq_zero (a := (X * (1 - X) : ℚ⟦X⟧)) h0
      (S - 1) (by simp [S_const])
    have : constantCoeff ((S - 1).subst (X * (1 - X) : ℚ⟦X⟧)) = 0 := h2
    rw [this, add_zero]
  have hS : S.subst (X * (1 - X) : ℚ⟦X⟧) = 1 - 2 * X := by
    have hne : S.subst (X * (1 - X) : ℚ⟦X⟧) + (1 - 2 * X) ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      rw [map_add, hc] at this
      simp [map_ofNat] at this
    have hm : (S.subst (X * (1 - X) : ℚ⟦X⟧) - (1 - 2 * X)) *
        (S.subst (X * (1 - X) : ℚ⟦X⟧) + (1 - 2 * X)) = 0 := by
      linear_combination hSq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hne)
  -- the generating function after the substitution
  have hGs : G.subst (X * (1 - X) : ℚ⟦X⟧) = riordanD * (1 - X) * (1 - 2 * X : ℚ⟦X⟧)⁻¹ := by
    have hGP : G * (4 - 28 * X + 30 * X ^ 2 + 72 * X ^ 3) =
        2 - 11 * X + 12 * X ^ 2 + (2 - 9 * X) * S := by
      rw [hG]; linear_combination (2 - 11 * X + 12 * X ^ 2 + (2 - 9 * X) * S) * i4
    have h := congrArg (substAlgHom hu) hGP
    simp only [map_sub, map_add, map_mul, map_ofNat, map_pow, substAlgHom_X] at h
    simp only [coe_substAlgHom] at h
    rw [hS] at h
    set u : ℚ⟦X⟧ := X * (1 - X) with hu'
    have hP : (4 - 28 * u + 30 * u ^ 2 + 72 * u ^ 3 : ℚ⟦X⟧) ≠ 0 := by
      intro h0
      have := congrArg constantCoeff h0
      simp [hu', map_ofNat] at this
    refine mul_right_cancel₀ hP ?_
    rw [h, hu']
    linear_combination (-(2 - 11 * u + 12 * u ^ 2 + (2 - 9 * u) * (1 - 2 * X))
      * (1 - 2 * X : ℚ⟦X⟧)⁻¹ * (1 - 2 * X)) * i3
      - (2 - 11 * u + 12 * u ^ 2 + (2 - 9 * u) * (1 - 2 * X)) * i2
  have hd : d⁄dX ℚ (X * (1 - X) : ℚ⟦X⟧) = 1 - 2 * X := by
    rw [Derivation.leibniz]; simp; ring
  have hx := extract (1 - X) (1 - X)⁻¹ G i1 n
  rw [a, ← hG, hT, ← hx, hGs, hd]
  congr 1
  linear_combination (-(riordanD * (1 - X : ℚ⟦X⟧)⁻¹ ^ n * ((1 - 2 * X : ℚ⟦X⟧)⁻¹ * (1 - 2 * X))))
      * i1 - riordanD * (1 - X : ℚ⟦X⟧)⁻¹ ^ n * i2

/-- Part (iii): the second conjecture of Mathar. -/
theorem part3 : ∀ n : ℕ, 4 ≤ n →
    4 * (n : ℚ) * a n + 2 * (-23 * (n : ℚ) + 22) * a (n - 1) + 156 * ((n : ℚ) - 2) * a (n - 2)
      + 9 * (-7 * (n : ℚ) + 38) * a (n - 3) + 162 * (-2 * (n : ℚ) + 5) * a (n - 4) = 0 := by
  have s := s_sq
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- the first-order differential equation of the generating function
  have q :
      C 4 * D A * X - C 46 * D A * X ^ 2 + C 156 * D A * X ^ 3 - C 63 * D A * X ^ 4
        - C 324 * D A * X ^ 5 - C 2 * A * X + C 153 * A * X ^ 3 - C 486 * A * X ^ 4 =
      C 2 * X - C 27 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (4 - 16 * X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (2 - 9 * X)
      (A * (4 - 28 * X + 30 * X ^ 2 + 72 * X ^ 3) - (2 - 11 * X + 12 * X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination X * h
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination c

end A191585C2

theorem OMA.solution : type_of% @OMA.S_oeis_a191585_c2.main :=
  ⟨A191585C2.part1, A191585C2.part2, A191585C2.part3⟩
