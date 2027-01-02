import OMAStatements.S_oeis_a157021_c2
import Mathlib

/-! Proof of oeis-a157021-c2. Part (i) is the proof on upstream main (first proof by @ivillar, PR #31870,
shorter proof by @czm111111), copied with renamed namespaces; it is also the source of the first-order
differential equation used for (iii). -/

namespace A157021C2

open PowerSeries OMA.S_oeis_a157021_c2

/-- The first-order differential equation of the former proof. -/
theorem ode (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 - 3 * X ^ 4)
    (hG : 2 * X ^ 4 * (1 - X) * G = (1 - 2 * X + 2 * X ^ 2) * ((1 - X) ^ 2 - S)) :
    d⁄dX ℚ G * (X - 7*X^2 + 22*X^3 - 40*X^4 + 41*X^5 - 19*X^6 - 4*X^7 + 6*X^8) +
      G * (4 - 25*X + 68*X^2 - 104*X^3 + 88*X^4 - 33*X^5 + 6*X^7) =
      4 - 20*X + 48*X^2 - 64*X^3 + 48*X^4 - 16*X^5 := by
  have h1 := congr(d⁄dX ℚ $hS)
  have h2 := congr(d⁄dX ℚ $hG)
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  apply mul_left_cancel₀ (mul_ne_zero (show (4 : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
    (pow_ne_zero 3 X_ne_zero))
  linear_combination (2-12*X+32*X^2-48*X^3+34*X^4-4*X^5-12*X^6)*h2 +
    (8-44*X+100*X^2-100*X^3+20*X^4+48*X^5)*hG -
    (1-2*X+2*X^2)^2 * (S*h1 - 2*(d⁄dX ℚ S)*hS)

theorem part1 : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 - 3 * X ^ 4 →
      coeff 0 S = 1 →
      2 * X ^ 4 * (1 - X) * G = (1 - 2 * X + 2 * X ^ 2) * ((1 - X) ^ 2 - S) →
      ∀ n : ℕ, 7 ≤ n →
        (4 + (n : ℚ)) * coeff n G + (-18 - 7 * (n : ℚ)) * coeff (n - 1) G +
          (24 + 22 * (n : ℚ)) * coeff (n - 2) G + (16 - 40 * (n : ℚ)) * coeff (n - 3) G +
          (-76 + 41 * (n : ℚ)) * coeff (n - 4) G + (62 - 19 * (n : ℚ)) * coeff (n - 5) G +
          (24 - 4 * (n : ℚ)) * coeff (n - 6) G + (-36 + 6 * (n : ℚ)) * coeff (n - 7) G = 0 := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := congr(d⁄dX ℚ $hS)
  have h2 := congr(d⁄dX ℚ $hG)
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have h : d⁄dX ℚ G * (X - 7*X^2 + 22*X^3 - 40*X^4 + 41*X^5 - 19*X^6 - 4*X^7 + 6*X^8) +
      G * (4 - 25*X + 68*X^2 - 104*X^3 + 88*X^4 - 33*X^5 + 6*X^7) =
      4 - 20*X + 48*X^2 - 64*X^3 + 48*X^4 - 16*X^5 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (4 : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
      (pow_ne_zero 3 X_ne_zero))
    linear_combination (2-12*X+32*X^2-48*X^3+34*X^4-4*X^5-12*X^6)*h2 +
      (8-44*X+100*X^2-100*X^3+20*X^4+48*X^5)*hG -
      (1-2*X+2*X^2)^2 * (S*h1 - 2*(d⁄dX ℚ S)*hS)
  have h := congrArg (coeff (m+7)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
    ← map_ofNat C] at h ⊢ <;>
  linarith

/-- The third-order equation behind Mathar's second recurrence. -/
theorem ode3 (G : ℚ⟦X⟧)
    (h : d⁄dX ℚ G * (X - 7*X^2 + 22*X^3 - 40*X^4 + 41*X^5 - 19*X^6 - 4*X^7 + 6*X^8) +
      G * (4 - 25*X + 68*X^2 - 104*X^3 + 88*X^4 - 33*X^5 + 6*X^7) =
      4 - 20*X + 48*X^2 - 64*X^3 + 48*X^4 - 16*X^5) :
    d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)) * (X^3 - 5*X^4 + 10*X^5 - 10*X^6 + X^7 + 3*X^8) +
      d⁄dX ℚ (d⁄dX ℚ G) * (-4*X^2 + 11*X^3 - 4*X^4 - 14*X^5 + 8*X^6 + 15*X^7) +
      d⁄dX ℚ G * (-18*X + 62*X^2 - 56*X^3 + 8*X^4 + 2*X^5 + 18*X^6) +
      G * (128 - 350*X + 280*X^2 - 72*X^3 + 6*X^5) =
      128 - 240*X + 160*X^2 - 32*X^3 := by
  have hd := congr(d⁄dX ℚ $h)
  have hdd := congr(d⁄dX ℚ $hd)
  simp [← map_ofNat C] at hd hdd
  simp only [map_ofNat] at hd hdd
  have hV : (2*X^2 - 2*X + 1 : ℚ⟦X⟧) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 fun h0 => ?_
    simpa using congrArg (constantCoeff) h0
  apply mul_left_cancel₀ hV
  linear_combination X^2*(2*X^2 - 2*X + 1) * hdd - 2*X*(12*X^2 - 11*X + 5) * hd +
    2*(44*X^2 - 39*X + 16) * h


/-- 1/(1-x). -/
noncomputable abbrev w : ℚ⟦X⟧ := mk 1

theorem hw : w * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℚ

/-- The substitution x ↦ x/(1-x). -/
noncomputable abbrev y : ℚ⟦X⟧ := X * w

theorem hy : HasSubst y := HasSubst.of_constantCoeff_zero' (by simp [y])

noncomputable abbrev φ : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := substAlgHom hy

theorem φX : φ X = y := by
  simp [φ, coe_substAlgHom, subst_X hy]

theorem coeff_w_mul_pow (n m : ℕ) : coeff n (w * y ^ m) = n.choose m := by
  have e : w * y ^ m = X ^ m * w ^ (m + 1) := by ring
  rw [e, mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul']
  split_ifs with hm
  · simp only [coeff_mk]
    rw [show m + (n - m) = n by omega]
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < m)]

theorem split (f : ℚ⟦X⟧) (n : ℕ) :
    f = (∑ m ∈ Finset.range (n + 1), C (coeff m f) * X ^ m) +
      X ^ (n + 1) * mk (fun k => coeff (k + (n + 1)) f) := by
  ext k
  rw [map_add, map_sum, coeff_X_pow_mul']
  simp only [coeff_C_mul_X_pow, coeff_mk]
  rw [Finset.sum_ite_eq]
  by_cases hk : k < n + 1
  · simp [hk, show ¬ n + 1 ≤ k by omega]
  · simp [hk, show n + 1 ≤ k by omega, Nat.sub_add_cancel (show n + 1 ≤ k by omega)]

theorem binom (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (w * φ f) = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ) * coeff m f := by
  conv_lhs => rw [split f n]
  rw [map_add, map_sum, mul_add, Finset.mul_sum, map_add, map_sum]
  have h2 : coeff n (w * φ (X ^ (n + 1) * mk (fun k => coeff (k + (n + 1)) f))) = 0 := by
    rw [map_mul φ, map_pow φ, φX, show w * (y ^ (n + 1) * φ (mk fun k => coeff (k + (n + 1)) f)) =
      X ^ (n + 1) * (w ^ (n + 2) * φ (mk fun k => coeff (k + (n + 1)) f)) by ring,
      coeff_X_pow_mul']
    simp
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul φ, map_pow φ, φX, show φ (C (coeff m f)) = C (coeff m f) by
    rw [← algebraMap_eq (R := ℚ)]; exact φ.commutes _]
  rw [show w * (C (coeff m f) * y ^ m) = C (coeff m f) * (w * y ^ m) by ring, coeff_C_mul,
    coeff_w_mul_pow, mul_comm]

/-- The Catalan series over ℚ. -/
noncomputable abbrev c : ℚ⟦X⟧ := map (Nat.castRingHom ℚ) catalanSeries

theorem hc : c = 1 + X * c ^ 2 := by
  have e := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at e
  simp only [c]; linear_combination -e

/-- c(x^4). -/
noncomputable abbrev P : ℚ⟦X⟧ := expand 4 (by norm_num) c

theorem hP : P = 1 + X ^ 4 * P ^ 2 := by
  have e := congrArg (expand 4 (by norm_num : (4 : ℕ) ≠ 0)) hc
  simpa only [map_add, map_mul, map_pow, map_one, expand_X] using e

theorem coeff_E (m : ℕ) : coeff m ((1 + X ^ 2) * P) =
    if 2 ∣ m then (catalan (m / 2 / 2) : ℚ) else 0 := by
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul', coeff_expand]
  simp only [c, coeff_map, catalanSeries_coeff, coeff_expand, Nat.coe_castRingHom]
  rw [Nat.div_div_eq_div_mul]
  split_ifs <;> first | (exfalso; omega) | (simp; done) | (simp only [zero_add]; congr 2; omega)

theorem even_sum (g : ℕ → ℚ) (N : ℕ) :
    ∑ m ∈ Finset.range N, (if 2 ∣ m then g (m / 2) else 0) =
      ∑ k ∈ Finset.range ((N + 1) / 2), g k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : 2 ∣ N
    · rw [if_pos h, show (N + 1 + 1) / 2 = (N + 1) / 2 + 1 by omega, Finset.sum_range_succ]
      congr 2; omega
    · rw [if_neg h, add_zero, show (N + 1 + 1) / 2 = (N + 1) / 2 by omega]

/-- The generating function of the binomial sum. -/
noncomputable abbrev B : ℚ⟦X⟧ := mk fun n => (a n : ℚ)

theorem hB : B = w * φ ((1 + X ^ 2) * P) := by
  ext n
  rw [binom, coeff_mk]
  simp only [coeff_E, mul_ite, mul_zero]
  have e : ∀ m ∈ Finset.range (n + 1),
      (if 2 ∣ m then (n.choose m : ℚ) * catalan (m / 2 / 2) else 0) =
      (if 2 ∣ m then (fun k => (n.choose (2 * k) : ℚ) * catalan (k / 2)) (m / 2) else 0) := by
    intro m _
    split_ifs with h
    · simp only [Nat.mul_div_cancel' h]
    · rfl
  rw [Finset.sum_congr rfl e, even_sum (fun k => (n.choose (2 * k) : ℚ) * catalan (k / 2)), show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
  simp only [a]; push_cast; rfl

/-- c(y^4) with y = x/(1-x). -/
noncomputable abbrev Py : ℚ⟦X⟧ := φ P

theorem hPy : Py = 1 + (X * w) ^ 4 * Py ^ 2 := by
  have e := congrArg φ hP
  simpa only [map_add, map_mul, map_pow, map_one, φX] using e

theorem hB2 : B = w * ((1 + (X * w) ^ 2) * Py) := by
  rw [hB, map_mul φ, map_add φ, map_one, map_pow φ, φX]

/-- The square root (1-x)^2 - 2x^4 c(y^4)/(1-x)^2. -/
noncomputable abbrev S0 : ℚ⟦X⟧ := (1 - X) ^ 2 - 2 * X ^ 4 * w ^ 2 * Py

theorem hS0 : S0 ^ 2 = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 - 3 * X ^ 4 := by
  simp only [S0]
  linear_combination (-4 * X ^ 4) * hPy + (4*Py*w*X^5 - 4*Py*w*X^4 - 4*Py*X^4) * hw

theorem hS00 : coeff 0 S0 = 1 := by
  simp [S0, coeff_zero_eq_constantCoeff]

theorem hGB : 2 * X ^ 4 * (1 - X) * B = (1 - 2 * X + 2 * X ^ 2) * ((1 - X) ^ 2 - S0) := by
  rw [hB2]; simp only [S0]
  linear_combination (2*Py*w^2*X^6 + 2*Py*w*X^5 - 2*Py*w*X^4) * hw

theorem uniq (S : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 - 3 * X ^ 4)
    (h0 : coeff 0 S = 1) : S = S0 := by
  have hne : S + S0 ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    rw [map_add, h0, hS00] at this
    norm_num at this
  have : (S - S0) * (S + S0) = 0 := by linear_combination hS - hS0
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)

theorem part2 : (∃ S : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 - 3 * X ^ 4 ∧ coeff 0 S = 1 ∧
        2 * X ^ 4 * (1 - X) * PowerSeries.mk (fun n => (a n : ℚ)) =
          (1 - 2 * X + 2 * X ^ 2) * ((1 - X) ^ 2 - S)) ∧
      ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 - 3 * X ^ 4 →
        coeff 0 S = 1 →
        2 * X ^ 4 * (1 - X) * G = (1 - 2 * X + 2 * X ^ 2) * ((1 - X) ^ 2 - S) →
        G = PowerSeries.mk (fun n => (a n : ℚ)) := by
  refine ⟨⟨S0, hS0, hS00, hGB⟩, fun S G hS h0 hG => ?_⟩
  rw [uniq S hS h0, ← hGB] at hG
  have hne : (2 * X ^ 4 * (1 - X) : ℚ⟦X⟧) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by simp [← map_ofNat C]) (pow_ne_zero 4 X_ne_zero)) ?_
    intro h
    simpa using congrArg constantCoeff h
  exact mul_left_cancel₀ hne hG

theorem part3 : ∀ n : ℕ, 5 ≤ n →
      ((n : ℚ) + 4) * ((n : ℚ) ^ 2 - 11 * n + 32) * a n +
        (-5 * (n : ℚ) ^ 3 + 41 * n ^ 2 - 26 * n - 360) * a (n - 1) +
        2 * (5 * (n : ℚ) ^ 3 - 47 * n ^ 2 + 112 * n + 64) * a (n - 2) +
        2 * (-5 * (n : ℚ) ^ 3 + 53 * n ^ 2 - 182 * n + 168) * a (n - 3) +
        ((n : ℚ) - 4) * ((n : ℚ) ^ 2 - 3 * n - 8) * a (n - 4) +
        3 * ((n : ℚ) - 4) * ((n : ℚ) ^ 2 - 9 * n + 22) * a (n - 5) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (m + 5)) (ode3 B (ode S0 B hS0 hGB))
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
    ← map_ofNat C, B] at h ⊢ <;>
  simp only [add_assoc, Nat.reduceAdd] at h ⊢ <;>
  linear_combination h

end A157021C2

theorem OMA.solution : type_of% @OMA.S_oeis_a157021_c2.main :=
  ⟨A157021C2.part1, A157021C2.part2, A157021C2.part3⟩
