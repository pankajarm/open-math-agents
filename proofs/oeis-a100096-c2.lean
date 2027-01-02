import OMAStatements.S_oeis_a100096_c2

/-!
# Proof of `oeis-a100096-c2`

- Part 1 (`parent_rec`): Mathar's fourth-order recurrence for the parent algebraic g.f.
  sequence `a`, adapted from `proofs/oeis-a100096.lean` (`@pattie7703` PR 19496; shortened on
  main by `@PrimordialAA` and `@mikkolaaks0` in PR 292477).
- Part 2 (`aInvCheb_eq_a`): Using `3 * J(m) = 2^m - (-1)^m`, decompose `3 * AInvCheb = H2 - Hm1`,
  where `H2 = ∑ (∑ C(n, k) 2^(n - 2k)) X^n` and `Hm1 = ∑ (∑ C(n, k) (-1)^(n - 2k)) X^n`.
  Prove `F0 * S = 1` via the ODE `(1 - 4X^2) * F0' = 4X * F0`, prove
  `(2 - 5X) * H2 = (1 - X) * F0 + 1` via Pascal's identity, and prove
  `2 * (1 + 2X) * Hm1 = (1 + 2X) * F0 + 1` via binomial symmetry. Combining these gives
  `(4 - 10X - 16X^2 + 40X^3) * AInvCheb = 3X - 6X^2 + X*S`, hence `aInvCheb n = a n`.
- Part 3 (`invCheb_rec`, `jacobsthal_gf`, `cheb_inv`, `gf_first`): Immediate from `aInvCheb = a`,
  substitution `X ↦ X / (1 + X^2)`, and exact algebraic factorization.

Credit: `@pankajarm`; extending `oeis-a100096` by `@vivanpoddar` (statement, PR 17434),
`@pattie7703` (first proof, PR 19496), `@PrimordialAA` (earlier shortening on main), and
`@mikkolaaks0` (PR 292477, current proof on main).
-/

namespace A100096C2

open PowerSeries OMA.S_oeis_a100096_c2

private noncomputable abbrev D := d⁄dX ℚ

private lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

private lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

private lemma constantCoeff_subst_eq {f u : ℚ⟦X⟧} (hu0 : u.constantCoeff = 0) :
    constantCoeff (f.subst u) = constantCoeff f := by
  have hu : HasSubst u := .of_constantCoeff_zero' hu0
  have hf : (f - C (constantCoeff f)).constantCoeff = 0 := by simp
  have h0 := PowerSeries.constantCoeff_subst_eq_zero hu0 (f - C (constantCoeff f)) hf
  rw [← coe_substAlgHom hu, map_sub] at h0
  change constantCoeff
    ((substAlgHom hu) f - (substAlgHom hu) (algebraMap ℚ ℚ⟦X⟧ (constantCoeff f))) = 0 at h0
  rw [AlgHom.commutes, coe_substAlgHom hu] at h0
  change constantCoeff (f.subst u - C (constantCoeff f)) = 0 at h0
  simp only [map_sub, constantCoeff_C] at h0
  exact sub_eq_zero.mp h0

private lemma S_constantCoeff : constantCoeff S = 1 := by
  rw [S, constantCoeff_subst_eq (by simp [R])]
  simp [PowerSeries.binomialSeries]

private lemma parent_rec : ∀ n : ℕ, 4 ≤ n →
    (-2 * (n : ℚ) + 2) * a n + ((n : ℚ) + 3) * a (n - 1) + (18 * (n : ℚ) - 36) * a (n - 2)
      + (-4 * (n : ℚ) - 8) * a (n - 3) + (-40 * (n : ℚ) + 120) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      -C 8 * D A * X + C 4 * D A * X ^ 2 + C 72 * D A * X ^ 3 - C 16 * D A * X ^ 4
        - C 160 * D A * X ^ 5 + C 8 * A + C 16 * A * X - C 80 * A * X ^ 3 - C 160 * A * X ^ 4 =
      C 12 * X ^ 2 := by
    refine mul_left_cancel₀ (a := (-1 + 2 * X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (X)
      (A * (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3) - (3 * X - 6 * X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [S_sq, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c

private lemma three_mul_jacobsthal (m : ℕ) :
    3 * (jacobsthal m : ℚ) = (2 : ℚ) ^ m - (-1 : ℚ) ^ m := by
  have hboth : ∀ n : ℕ,
      3 * (jacobsthal n : ℚ) = (2 : ℚ) ^ n - (-1 : ℚ) ^ n ∧
      3 * (jacobsthal (n + 1) : ℚ) = (2 : ℚ) ^ (n + 1) - (-1 : ℚ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      exact ⟨by simp [jacobsthal], by simp [jacobsthal]; norm_num⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp only [jacobsthal, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h1 := ih.1
      have h2 := ih.2
      rw [show k + 1 + 1 = k + 2 by omega]
      linear_combination h2 + 2 * h1
  exact (hboth m).1

private def f0 (n : ℕ) : ℚ :=
  if Even n then (Nat.choose n (n / 2) : ℚ) else 0

private noncomputable def F0 : PowerSeries ℚ :=
  PowerSeries.mk f0

private def h2seq (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (Nat.choose n k : ℚ) * (2 : ℚ) ^ (n - 2 * k)

private noncomputable def H2 : PowerSeries ℚ :=
  PowerSeries.mk h2seq

private def hm1seq (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (Nat.choose n k : ℚ) * (-1 : ℚ) ^ (n - 2 * k)

private noncomputable def Hm1 : PowerSeries ℚ :=
  PowerSeries.mk hm1seq

private lemma central_choose_step (k : ℕ) :
    (2 * k + 2) * Nat.choose (2 * k + 2) (k + 1) =
      4 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 2 by omega)
  rw [show 2 * k - k = k by omega] at h1
  rw [show 2 * k + 2 - (k + 1) = k + 1 by omega] at h2
  have hfac1 : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hpos : 0 < (k + 1) * (k.factorial * k.factorial) := by positivity
  have hmul : (2 * k + 2) * Nat.choose (2 * k + 2) (k + 1) * ((k + 1) * (k.factorial * k.factorial)) =
      4 * (2 * k + 1) * Nat.choose (2 * k) k * ((k + 1) * (k.factorial * k.factorial)) := by
    have heq : Nat.choose (2 * k + 2) (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) =
        (2 * k + 2) * (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by
      rw [← hfac2, h2, hfac1, h1]
    nlinarith
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma F0_ode : (1 - 4 * (X : ℚ⟦X⟧) ^ 2) * d⁄dX ℚ F0 = 4 * X * F0 := by
  have h4 : (4 : ℚ⟦X⟧) = C 4 := (map_ofNat (C (R := ℚ)) 4).symm
  ext n
  have hl : (1 - 4 * (X : ℚ⟦X⟧) ^ 2) * d⁄dX ℚ F0 =
      d⁄dX ℚ F0 - C 4 * (X ^ 2 * d⁄dX ℚ F0) := by
    rw [← h4]; ring
  have hr : 4 * (X : ℚ⟦X⟧) * F0 = C 4 * (X * F0) := by
    rw [← h4]; ring
  rw [hl, hr]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero =>
      simp only [Nat.add_zero, map_sub, coeff_C_mul, coeff_zero_eq_constantCoeff, map_mul,
        map_pow, constantCoeff_X, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, sub_zero]
      rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
      simp [F0, f0]
    | succ j =>
      have hodd1 : ¬ Even (2 * j + 3) := by rw [Nat.even_iff]; omega
      have hodd2 : ¬ Even (2 * j + 1) := by rw [Nat.even_iff]; omega
      have hcoeff : coeff (j + 1 + (j + 1)) (X ^ 2 * d⁄dX ℚ F0) =
          coeff (2 * j) (d⁄dX ℚ F0) := by
        rw [show j + 1 + (j + 1) = 2 * j + 2 by omega, coeff_X_pow_mul']
        simp
      have hcoeff2 : coeff (j + 1 + (j + 1)) (X * F0) = coeff (2 * j + 1) F0 := by
        rw [show j + 1 + (j + 1) = (2 * j + 1) + 1 by omega, coeff_succ_X_mul]
      simp only [map_sub, coeff_C_mul, hcoeff, hcoeff2]
      rw [show j + 1 + (j + 1) = 2 * j + 2 by omega]
      simp [F0, f0, coeff_derivative, hodd1, hodd2]
  · cases k with
    | zero =>
      have h0 : coeff 1 ((X : ℚ⟦X⟧) ^ 2 * d⁄dX ℚ F0) = 0 := by
        rw [coeff_X_pow_mul']
        simp
      have h1 : coeff 1 ((X : ℚ⟦X⟧) * F0) = 1 := by
        rw [coeff_succ_X_mul]
        simp [F0, f0]
      simp only [Nat.mul_zero, Nat.zero_add, map_sub, coeff_C_mul, h0, h1, coeff_derivative]
      simp [F0, f0]
      norm_num
    | succ j =>
      have hev1 : Even (2 * (j + 1) + 2) := ⟨j + 2, by omega⟩
      have hev2 : Even (2 * j + 2) := ⟨j + 1, by omega⟩
      have hstep : ((2 * (j + 1) + 2 : ℕ) : ℚ) * (Nat.choose (2 * (j + 1) + 2) (j + 2) : ℚ) =
          4 * ((2 * (j + 1) + 1 : ℕ) : ℚ) * (Nat.choose (2 * (j + 1)) (j + 1) : ℚ) := by
        exact_mod_cast central_choose_step (j + 1)
      have hcoeff : coeff (2 * (j + 1) + 1) (X ^ 2 * d⁄dX ℚ F0) =
          coeff (2 * j + 1) (d⁄dX ℚ F0) := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, coeff_X_pow_mul']
        simp
      have hcoeff2 : coeff (2 * (j + 1) + 1) (X * F0) = coeff (2 * j + 2) F0 := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, coeff_succ_X_mul]
      simp only [map_sub, coeff_C_mul, hcoeff, hcoeff2, coeff_derivative]
      simp only [F0, coeff_mk, f0, show 2 * (j + 1) + 1 + 1 = 2 * (j + 1) + 2 by omega,
        show 2 * j + 1 + 1 = 2 * j + 2 by omega, hev1, hev2, ↓reduceIte,
        show (2 * (j + 1) + 2) / 2 = j + 2 by omega,
        show (2 * j + 2) / 2 = j + 1 by omega]
      rw [show 2 * j + 2 = 2 * (j + 1) by omega] at *
      push_cast at hstep ⊢
      linarith

private lemma F0_mul_S : F0 * S = 1 := by
  have hS2 : S ^ 2 = 1 - 4 * (X : ℚ⟦X⟧) ^ 2 := S_sq
  have hdS2 := congrArg (d⁄dX ℚ) hS2
  have hSdS : S * d⁄dX ℚ S = -4 * X := by
    simp [← map_ofNat C] at hdS2
    simp only [map_ofNat] at hdS2
    have h2 : (2 : ℚ⟦X⟧) * (S * d⁄dX ℚ S) = (2 : ℚ⟦X⟧) * (-4 * X) := by
      linear_combination hdS2
    exact mul_left_cancel₀
      (show (2 : ℚ⟦X⟧) ≠ 0 from fun z => by
        have := congrArg constantCoeff z
        simp [← map_ofNat C] at this) h2
  have hd : S * d⁄dX ℚ (F0 * S) = 0 := by
    rw [Derivation.leibniz]
    calc
      S * (F0 • d⁄dX ℚ S + S • d⁄dX ℚ F0)
          = F0 * (S * d⁄dX ℚ S) + S ^ 2 * d⁄dX ℚ F0 := by
            simp only [smul_eq_mul]; ring
      _ = F0 * (-4 * X) + (1 - 4 * X ^ 2) * d⁄dX ℚ F0 := by
            rw [hSdS, hS2]
      _ = 0 := by
            rw [F0_ode]; ring
  have hzero : d⁄dX ℚ (F0 * S) = 0 := by
    have hu : IsUnit S := by
      rw [PowerSeries.isUnit_iff_constantCoeff, S_constantCoeff]
      exact isUnit_one
    exact hu.mul_right_eq_zero.mp hd
  ext n
  cases n with
  | zero =>
    simp [F0, f0, S_constantCoeff]
  | succ k =>
    have hc := congrArg (coeff k) hzero
    rw [coeff_derivative, map_zero] at hc
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h0 : coeff (k + 1) (F0 * S) = 0 := by
      rcases mul_eq_zero.mp hc with h | h
      · exact h
      · exact absurd h hne
    simpa using h0

private lemma two_mul_h2seq_odd (m : ℕ) :
    2 * h2seq (2 * m + 1) = 5 * h2seq (2 * m) - (Nat.choose (2 * m) m : ℚ) := by
  unfold h2seq
  rw [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]
  rw [Finset.sum_range_succ']
  have hsplit :
      ∑ k ∈ Finset.range m, (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1)) =
      ∑ k ∈ Finset.range m, ((Nat.choose (2 * m) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1)) +
        (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1))) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [hsplit, Finset.sum_add_distrib]
  have hsum1 :
      2 * (∑ k ∈ Finset.range m, (Nat.choose (2 * m) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1)) +
        (Nat.choose (2 * m + 1) 0 : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * 0)) =
      4 * ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m - 2 * k) := by
    rw [Finset.sum_range_succ' (fun k => (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m - 2 * k)) m]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have he : 2 * m + 1 - 2 * (k + 1) = (2 * m - 2 * (k + 1)) + 1 := by omega
      rw [he, pow_succ]
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.mul_zero, Nat.sub_zero, pow_succ]
      ring
  have hsum2 :
      2 * ∑ k ∈ Finset.range m, (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1)) =
      (∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m - 2 * k)) -
        (Nat.choose (2 * m) m : ℚ) := by
    rw [Finset.sum_range_succ (fun k => (Nat.choose (2 * m) k : ℚ) * (2 : ℚ) ^ (2 * m - 2 * k)) m]
    rw [show 2 * m - 2 * m = 0 by omega, pow_zero, mul_one, add_sub_cancel_right]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have he : 2 * m - 2 * k = (2 * m + 1 - 2 * (k + 1)) + 1 := by omega
    rw [he, pow_succ]
    ring
  linarith

private lemma two_mul_h2seq_even (m : ℕ) :
    2 * h2seq (2 * m + 2) = 5 * h2seq (2 * m + 1) + (Nat.choose (2 * m + 2) (m + 1) : ℚ) := by
  unfold h2seq
  rw [show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]
  rw [Finset.sum_range_succ']
  have hsplit :
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (2 * m + 2) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1)) =
      ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1)) +
         (Nat.choose (2 * m + 1) k : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1))) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [hsplit, Finset.sum_add_distrib]
  have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have hs := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega] at hs
    exact hs.symm
  have hcent : (Nat.choose (2 * m + 2) (m + 1) : ℚ) = 2 * (Nat.choose (2 * m + 1) (m + 1) : ℚ) := by
    have hnat : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, hsym]
      omega
    exact_mod_cast hnat
  have hsum1 :
      2 * (∑ k ∈ Finset.range (m + 1),
            (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1)) +
          (Nat.choose (2 * m + 2) 0 : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * 0)) =
      4 * (∑ k ∈ Finset.range (m + 1),
            (Nat.choose (2 * m + 1) k : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * k)) +
        (Nat.choose (2 * m + 2) (m + 1) : ℚ) := by
    rw [Finset.sum_range_succ (fun k =>
      (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1))) m]
    rw [Finset.sum_range_succ' (fun k =>
      (Nat.choose (2 * m + 1) k : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * k)) m]
    have hmid :
        2 * ∑ k ∈ Finset.range m,
          (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1)) =
        4 * ∑ k ∈ Finset.range m,
          (Nat.choose (2 * m + 1) (k + 1) : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * (k + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have he : 2 * m + 2 - 2 * (k + 1) = (2 * m + 1 - 2 * (k + 1)) + 1 := by omega
      rw [he, pow_succ]
      ring
    have hlast : (2 : ℚ) ^ (2 * m + 2 - 2 * (m + 1)) = 1 := by
      rw [show 2 * m + 2 - 2 * (m + 1) = 0 by omega, pow_zero]
    have hzero : 2 * ((Nat.choose (2 * m + 2) 0 : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * 0)) =
        4 * ((Nat.choose (2 * m + 1) 0 : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * 0)) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.mul_zero, Nat.sub_zero, pow_succ]
      ring
    rw [hlast, mul_one]
    linarith
  have hsum2 :
      2 * ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (2 * m + 1) k : ℚ) * (2 : ℚ) ^ (2 * m + 2 - 2 * (k + 1)) =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (2 * m + 1) k : ℚ) * (2 : ℚ) ^ (2 * m + 1 - 2 * k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have he : 2 * m + 1 - 2 * k = (2 * m + 2 - 2 * (k + 1)) + 1 := by omega
    rw [he, pow_succ]
    ring
  linarith

private lemma H2_eq : (2 - 5 * (X : ℚ⟦X⟧)) * H2 = (1 - X) * F0 + 1 := by
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat (C (R := ℚ)) 2).symm
  have h5 : (5 : ℚ⟦X⟧) = C 5 := (map_ofNat (C (R := ℚ)) 5).symm
  have hl : (2 - 5 * (X : ℚ⟦X⟧)) * H2 = C 2 * H2 - C 5 * (X * H2) := by
    rw [← h2, ← h5]; ring
  have hr : (1 - (X : ℚ⟦X⟧)) * F0 + 1 = F0 - X * F0 + 1 := by ring
  ext n
  rw [hl, hr]
  cases n with
  | zero =>
    simp [H2, F0, h2seq, f0]
    norm_num
  | succ k =>
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hodd : ¬ Even (m + m + 1) := by rw [Nat.even_iff]; omega
      have hev : Even (m + m) := ⟨m, rfl⟩
      have hs := two_mul_h2seq_odd m
      rw [show 2 * m = m + m by omega] at hs
      simp [H2, F0, f0, hodd, hev, show (m + m) / 2 = m by omega]
      linarith
    · have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      have hodd : ¬ Even (2 * m + 1) := by rw [Nat.even_iff]; omega
      have hs := two_mul_h2seq_even m
      simp [H2, F0, f0, hev, hodd, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
        show (2 * m + 2) / 2 = m + 1 by omega]
      linarith

private lemma two_mul_hm1seq (n : ℕ) : 2 * hm1seq n = f0 n + (-2 : ℚ) ^ n := by
  unfold hm1seq
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsum_half :
        2 * ∑ k ∈ Finset.range (m + 1), Nat.choose (m + m) k =
        2 ^ (m + m) + Nat.choose (m + m) m := by
      have htot := Nat.sum_range_choose (m + m)
      rw [show m + m + 1 = (m + 1) + m by omega, Finset.sum_range_add] at htot
      have htail :
          ∑ k ∈ Finset.range m, Nat.choose (m + m) (m + 1 + k) =
          ∑ k ∈ Finset.range m, Nat.choose (m + m) k := by
        have h1 :
            ∑ k ∈ Finset.range m, Nat.choose (m + m) (m + 1 + k) =
            ∑ k ∈ Finset.range m, Nat.choose (m + m) (m - 1 - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          have hs := Nat.choose_symm (show m + 1 + k ≤ m + m by omega)
          rw [show m + m - (m + 1 + k) = m - 1 - k by omega] at hs
          exact hs.symm
        rw [h1]
        exact Finset.sum_range_reflect (fun k => Nat.choose (m + m) k) m
      rw [htail] at htot
      rw [Finset.sum_range_succ (fun k => Nat.choose (m + m) k) m] at htot ⊢
      omega
    have hev : Even (m + m) := ⟨m, rfl⟩
    have hpow : ∀ k ∈ Finset.range ((m + m) / 2 + 1), (-1 : ℚ) ^ (m + m - 2 * k) = 1 := by
      intro k hk
      rw [Finset.mem_range] at hk
      have he : Even (m + m - 2 * k) := ⟨m - k, by omega⟩
      exact he.neg_one_pow
    rw [Finset.sum_congr rfl (fun k hk => by rw [hpow k hk, mul_one])]
    rw [show (m + m) / 2 = m by omega]
    simp only [f0, hev, ↓reduceIte, show (m + m) / 2 = m by omega]
    have hq : 2 * ∑ k ∈ Finset.range (m + 1), (Nat.choose (m + m) k : ℚ) =
        (2 : ℚ) ^ (m + m) + (Nat.choose (m + m) m : ℚ) := by
      exact_mod_cast hsum_half
    have hm2 : (-2 : ℚ) ^ (m + m) = (2 : ℚ) ^ (m + m) := by
      rw [show (-2 : ℚ) = (-1) * 2 by norm_num, mul_pow, hev.neg_one_pow, one_mul]
    linarith
  · have hsum_half :
        2 * ∑ k ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) k = 2 ^ (2 * m + 1) := by
      have htot := Nat.sum_range_choose (2 * m + 1)
      rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add] at htot
      have htail :
          ∑ k ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) (m + 1 + k) =
          ∑ k ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) k := by
        have h1 :
            ∑ k ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) (m + 1 + k) =
            ∑ k ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) (m - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          have hs := Nat.choose_symm (show m + 1 + k ≤ 2 * m + 1 by omega)
          rw [show 2 * m + 1 - (m + 1 + k) = m - k by omega] at hs
          exact hs.symm
        rw [h1]
        exact Finset.sum_range_reflect (fun k => Nat.choose (2 * m + 1) k) (m + 1)
      omega
    have hodd : ¬ Even (2 * m + 1) := by rw [Nat.even_iff]; omega
    have hpow : ∀ k ∈ Finset.range ((2 * m + 1) / 2 + 1), (-1 : ℚ) ^ (2 * m + 1 - 2 * k) = -1 := by
      intro k hk
      rw [Finset.mem_range] at hk
      have ho : Odd (2 * m + 1 - 2 * k) := ⟨m - k, by omega⟩
      exact ho.neg_one_pow
    rw [Finset.sum_congr rfl (fun k hk => by rw [hpow k hk])]
    rw [show (2 * m + 1) / 2 = m by omega]
    simp only [f0, hodd, ↓reduceIte, zero_add, mul_neg_one, Finset.sum_neg_distrib]
    have hq : 2 * ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) k : ℚ) =
        (2 : ℚ) ^ (2 * m + 1) := by
      exact_mod_cast hsum_half
    have hm2 : (-2 : ℚ) ^ (2 * m + 1) = -((2 : ℚ) ^ (2 * m + 1)) := by
      have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [show (-2 : ℚ) = (-1) * 2 by norm_num, mul_pow, ho.neg_one_pow]
      ring
    linarith

private lemma Hm1_eq : 2 * (1 + 2 * (X : ℚ⟦X⟧)) * Hm1 = (1 + 2 * X) * F0 + 1 := by
  have hgeom : (1 + 2 * (X : ℚ⟦X⟧)) * PowerSeries.mk (fun n => (-2 : ℚ) ^ n) = 1 := by
    have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat (C (R := ℚ)) 2).symm
    have hl : (1 + 2 * (X : ℚ⟦X⟧)) * PowerSeries.mk (fun n => (-2 : ℚ) ^ n) =
        PowerSeries.mk (fun n => (-2 : ℚ) ^ n) +
          C 2 * (X * PowerSeries.mk (fun n => (-2 : ℚ) ^ n)) := by
      rw [← h2]; ring
    ext n
    rw [hl]
    cases n with
    | zero => simp
    | succ k =>
      simp [pow_succ]
      ring
  have h2Hm1 : 2 * Hm1 = F0 + PowerSeries.mk (fun n => (-2 : ℚ) ^ n) := by
    have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat (C (R := ℚ)) 2).symm
    ext n
    rw [h2]
    simp only [map_add, coeff_C_mul, Hm1, F0, coeff_mk]
    exact two_mul_hm1seq n
  calc
    2 * (1 + 2 * (X : ℚ⟦X⟧)) * Hm1
        = (1 + 2 * X) * (2 * Hm1) := by ring
    _ = (1 + 2 * X) * (F0 + PowerSeries.mk (fun n => (-2 : ℚ) ^ n)) := by rw [h2Hm1]
    _ = (1 + 2 * X) * F0 + (1 + 2 * X) * PowerSeries.mk (fun n => (-2 : ℚ) ^ n) := by ring
    _ = (1 + 2 * X) * F0 + 1 := by rw [hgeom]

private lemma three_mul_AInvCheb : 3 * AInvCheb = H2 - Hm1 := by
  have h3 : (3 : ℚ⟦X⟧) = C 3 := (map_ofNat (C (R := ℚ)) 3).symm
  ext n
  rw [h3]
  simp only [map_sub, coeff_C_mul, AInvCheb, H2, Hm1, coeff_mk]
  unfold aInvCheb h2seq hm1seq
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hj := three_mul_jacobsthal (n - 2 * k)
  linear_combination (Nat.choose n k : ℚ) * hj

private lemma AInvCheb_mul_mid :
    (2 * (2 - 5 * X) * (1 + 2 * X) : ℚ⟦X⟧) * AInvCheb = X * (1 + 2 * X) * F0 + 3 * X := by
  have h6 : (3 : ℚ⟦X⟧) * ((2 * (2 - 5 * X) * (1 + 2 * X)) * AInvCheb) =
      (3 : ℚ⟦X⟧) * (X * (1 + 2 * X) * F0 + 3 * X) := by
    calc
      (3 : ℚ⟦X⟧) * ((2 * (2 - 5 * X) * (1 + 2 * X)) * AInvCheb)
          = 2 * (2 - 5 * X) * (1 + 2 * X) * (3 * AInvCheb) := by ring
      _ = 2 * (2 - 5 * X) * (1 + 2 * X) * (H2 - Hm1) := by rw [three_mul_AInvCheb]
      _ = 2 * (1 + 2 * X) * ((2 - 5 * X) * H2) - (2 - 5 * X) * (2 * (1 + 2 * X) * Hm1) := by ring
      _ = 2 * (1 + 2 * X) * ((1 - X) * F0 + 1) - (2 - 5 * X) * ((1 + 2 * X) * F0 + 1) := by
            rw [H2_eq, Hm1_eq]
      _ = (3 : ℚ⟦X⟧) * (X * (1 + 2 * X) * F0 + 3 * X) := by ring
  exact mul_left_cancel₀
    (show (3 : ℚ⟦X⟧) ≠ 0 from fun z => by
      have := congrArg constantCoeff z
      simp [← map_ofNat C] at this) h6

private lemma AInvCheb_mul_denom :
    (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧) * AInvCheb = 3 * X - 6 * X ^ 2 + X * S := by
  have hS : (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧) * S * AInvCheb =
      S * (3 * X - 6 * X ^ 2 + X * S) := by
    calc
      (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧) * S * AInvCheb
          = (1 - 2 * X) * S * ((2 * (2 - 5 * X) * (1 + 2 * X)) * AInvCheb) := by ring
      _ = (1 - 2 * X) * S * (X * (1 + 2 * X) * F0 + 3 * X) := by rw [AInvCheb_mul_mid]
      _ = X * (1 - 4 * X ^ 2) * (F0 * S) + (3 * X - 6 * X ^ 2) * S := by ring
      _ = X * (1 - 4 * X ^ 2) * 1 + (3 * X - 6 * X ^ 2) * S := by rw [F0_mul_S]
      _ = X * S ^ 2 + (3 * X - 6 * X ^ 2) * S := by rw [S_sq, R]; ring
      _ = S * (3 * X - 6 * X ^ 2 + X * S) := by ring
  calc
    (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧) * AInvCheb
        = F0 * ((4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3) * S * AInvCheb) := by
          rw [show F0 * ((4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3) * S * AInvCheb) =
            (F0 * S) * ((4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3) * AInvCheb) by ring,
            F0_mul_S, one_mul]
    _ = F0 * (S * (3 * X - 6 * X ^ 2 + X * S)) := by rw [hS]
    _ = (F0 * S) * (3 * X - 6 * X ^ 2 + X * S) := by ring
    _ = 3 * X - 6 * X ^ 2 + X * S := by rw [F0_mul_S, one_mul]

private lemma AInvCheb_eq_G :
    AInvCheb = (3 * X - 6 * X ^ 2 + (X) * S) *
      (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
    (by rw [mul_comm]; exact AInvCheb_mul_denom)

private lemma aInvCheb_eq_a (n : ℕ) : aInvCheb n = a n := by
  have h := congrArg (coeff n) AInvCheb_eq_G
  simpa [AInvCheb, a] using h

private lemma invCheb_rec : ∀ n : ℕ, 4 ≤ n →
    (-2 * (n : ℚ) + 2) * aInvCheb n + ((n : ℚ) + 3) * aInvCheb (n - 1)
      + (18 * (n : ℚ) - 36) * aInvCheb (n - 2) + (-4 * (n : ℚ) - 8) * aInvCheb (n - 3)
      + (-40 * (n : ℚ) + 120) * aInvCheb (n - 4) = 0 := by
  intro n hn
  simp only [aInvCheb_eq_a]
  exact parent_rec n hn

private lemma jacobsthal_gf :
    PowerSeries.mk (fun n => (jacobsthal n : ℚ)) = X * (1 - X - 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat (C (R := ℚ)) 2).symm
  set J : ℚ⟦X⟧ := PowerSeries.mk (fun n => (jacobsthal n : ℚ))
  have hl : J * (1 - X - 2 * X ^ 2) = J - X * J - C 2 * (X ^ 2 * J) := by
    rw [← h2]; ring
  ext n
  rw [hl]
  cases n with
  | zero => simp [J, jacobsthal]
  | succ m =>
    cases m with
    | zero =>
      have h0 : coeff 1 ((X : ℚ⟦X⟧) ^ 2 * J) = 0 := by
        rw [coeff_X_pow_mul']; simp
      simp [J, jacobsthal, h0]
    | succ k =>
      have h2k : coeff (k + 2) ((X : ℚ⟦X⟧) ^ 2 * J) = (jacobsthal k : ℚ) := by
        rw [coeff_X_pow_mul']; simp [J]
      simp [J, jacobsthal, h2k, coeff_X]

private lemma cheb_inv :
    ((1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) *
      AInvCheb.subst (X * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) =
        X * (1 - X - 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ := by
  set u : ℚ⟦X⟧ := X * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹
  have hu : HasSubst u := .of_constantCoeff_zero' (by simp [u])
  have h1p : (1 + (X : ℚ⟦X⟧) ^ 2) * (1 + X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hu_mul : (1 + (X : ℚ⟦X⟧) ^ 2) * u = X := by
    change (1 + X ^ 2) * (X * (1 + X ^ 2)⁻¹) = X
    rw [mul_left_comm, h1p, mul_one]
  have hSu_sq : (S.subst u) ^ 2 = ((1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) ^ 2 := by
    rw [← subst_pow hu, S_sq, R, ← coe_substAlgHom hu]
    simp only [map_sub, map_one, map_mul, map_ofNat, map_pow, substAlgHom_X]
    calc
      1 - 4 * u ^ 2
          = ((1 + X ^ 2) ^ 2 - 4 * ((1 + X ^ 2) * u) ^ 2) * ((1 + X ^ 2)⁻¹) ^ 2 := by
            have hsq : ((1 + (X : ℚ⟦X⟧) ^ 2) * (1 + X ^ 2)⁻¹) ^ 2 = 1 := by rw [h1p, one_pow]
            linear_combination -(1 - 4 * u ^ 2) * hsq
      _ = ((1 + X ^ 2) ^ 2 - 4 * X ^ 2) * ((1 + X ^ 2)⁻¹) ^ 2 := by rw [hu_mul]
      _ = ((1 - X ^ 2) * (1 + X ^ 2)⁻¹) ^ 2 := by ring
  have hSu : S.subst u = (1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹ := by
    have hdiff : (S.subst u + (1 - X ^ 2) * (1 + X ^ 2)⁻¹) *
        (S.subst u - (1 - X ^ 2) * (1 + X ^ 2)⁻¹) = 0 := by
      linear_combination hSu_sq
    have hunit : IsUnit (S.subst u + (1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hcs : constantCoeff (S.subst u) = 1 := by
        rw [constantCoeff_subst_eq (by simp [u]), S_constantCoeff]
      have hci : constantCoeff ((1 + (X : ℚ⟦X⟧) ^ 2)⁻¹) = 1 := by simp
      simp only [map_add, map_mul, map_sub, map_one, map_pow, constantCoeff_X, hcs, hci]
      norm_num
    have hzero : S.subst u - (1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹ = 0 :=
      hunit.mul_left_cancel (by simpa [mul_zero] using hdiff)
    exact sub_eq_zero.mp hzero
  have hS_mid : (2 * (2 - 5 * X) * (1 + 2 * X) : ℚ⟦X⟧) * (S * AInvCheb) =
      X * (1 + 2 * X + 3 * S) := by
    calc
      (2 * (2 - 5 * X) * (1 + 2 * X) : ℚ⟦X⟧) * (S * AInvCheb)
          = S * ((2 * (2 - 5 * X) * (1 + 2 * X)) * AInvCheb) := by ring
      _ = S * (X * (1 + 2 * X) * F0 + 3 * X) := by rw [AInvCheb_mul_mid]
      _ = X * (1 + 2 * X) * (F0 * S) + 3 * X * S := by ring
      _ = X * (1 + 2 * X) * 1 + 3 * X * S := by rw [F0_mul_S]
      _ = X * (1 + 2 * X + 3 * S) := by ring
  have hsub := congrArg (PowerSeries.substAlgHom hu) hS_mid
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, substAlgHom_X,
    coe_substAlgHom hu] at hsub
  rw [hSu] at hsub
  have hpoly :
      (2 * (2 - X) * (1 + X) : ℚ⟦X⟧) *
        ((1 - X - 2 * X ^ 2) * (((1 - X ^ 2) * (1 + X ^ 2)⁻¹) * AInvCheb.subst u)) =
      (2 * (2 - X) * (1 + X) : ℚ⟦X⟧) * X := by
    have h1 := congrArg (fun p => (1 + X ^ 2) ^ 2 * p) hsub
    have h1' :
        (2 * (2 * (1 + X ^ 2) - 5 * ((1 + X ^ 2) * u)) *
            ((1 + X ^ 2) + 2 * ((1 + X ^ 2) * u))) *
          (((1 - X ^ 2) * (1 + X ^ 2)⁻¹) * AInvCheb.subst u) =
        ((1 + X ^ 2) * u) *
          ((1 + X ^ 2) + 2 * ((1 + X ^ 2) * u) +
            3 * (1 - X ^ 2) * ((1 + X ^ 2) * (1 + X ^ 2)⁻¹)) := by
      linear_combination h1
    rw [hu_mul, h1p] at h1'
    linear_combination h1'
  have hunit2 : IsUnit (2 * (2 - X) * (1 + X) : ℚ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [← map_ofNat C]
  have hcancel :
      (1 - X - 2 * X ^ 2 : ℚ⟦X⟧) * (((1 - X ^ 2) * (1 + X ^ 2)⁻¹) * AInvCheb.subst u) = X :=
    hunit2.mul_left_cancel hpoly
  exact (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
    (by rw [mul_comm]; exact hcancel)

private lemma gf_first :
    AInvCheb =
      X * S * (3 * S + 2 * X + 1) *
        (2 * (4 * X ^ 2 - 1) * (10 * X ^ 2 + X - 2) : ℚ⟦X⟧)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).2
  calc
    AInvCheb * (2 * (4 * X ^ 2 - 1) * (10 * X ^ 2 + X - 2))
        = (1 - 4 * X ^ 2) * ((2 * (2 - 5 * X) * (1 + 2 * X)) * AInvCheb) := by ring
    _ = S ^ 2 * (X * (1 + 2 * X) * F0 + 3 * X) := by rw [AInvCheb_mul_mid, S_sq, R]
    _ = X * S * (2 * X + 1) * (F0 * S) + 3 * X * S ^ 2 := by ring
    _ = X * S * (2 * X + 1) * 1 + 3 * X * S ^ 2 := by rw [F0_mul_S]
    _ = X * S * (3 * S + 2 * X + 1) := by ring

end A100096C2

theorem OMA.solution : type_of% @OMA.S_oeis_a100096_c2.main :=
  ⟨A100096C2.parent_rec, A100096C2.invCheb_rec, A100096C2.aInvCheb_eq_a,
    ⟨A100096C2.jacobsthal_gf, A100096C2.cheb_inv⟩, A100096C2.gf_first⟩
