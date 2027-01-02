import OMAStatements.S_oeis_a162533_c2
import Mathlib
open PowerSeries OMA.S_oeis_a162533_c2

-- Credit for part (i): @pattie7703 (first proof), @jacksundaynature (#130671), @czm111111 (shorter proof).
-- Source: https://oeis.org/A162533, generating function by Paul Barry and recurrence by R. J. Mathar.
-- The square root calculation is from the previous proof.

namespace A162533c2Proof

lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, sq, ← subst_mul u, ← binomialSeries_add, add_halves, ← Nat.cast_one (R := ℚ), binomialSeries_nat]
  simp [← coe_substAlgHom u, substAlgHom_X]

theorem parent_main : ∀ n : ℕ, 5 ≤ n →
    (n : ℚ) * a n + (-5 * (n : ℚ) + 4) * a (n - 1) + (8 * (n : ℚ) - 14) * a (n - 2)
      + (-4 * (n : ℚ) + 12) * a (n - 3) + (-4 * (n : ℚ) + 8) * a (n - 4)
      + (4 * (n : ℚ) - 16) * a (n - 5) = 0 := by
  have s : S ^ 2 = R := S_sq
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  let A := ((1 - X) * S) * R⁻¹
  have ha (i : ℕ) : a i = coeff i A := rfl
  simp only [ha]
  have e : A * S = 1 - X := by
    unfold A
    rw [mul_right_comm, mul_assoc (1-X), ← pow_two, s, mul_assoc, PowerSeries.mul_inv_cancel]
    · simp
    · simp [R]
  have q : 2 * ((1-X) * (R * d⁄dX ℚ A)) + (2 * R + (1-X) * d⁄dX ℚ R) * A = 0 := by
    have h := congr(d⁄dX ℚ $e)
    rw [← s, ← e]
    simp at h ⊢
    linear_combination 2 * S^2 * A * h
  have c := congr(coeff (k+4) $q)
  cases k <;> simp [R, ← map_ofNat C, sub_mul, add_mul,
    pow_succ, mul_assoc, coeff_derivative] at c ⊢ <;>
    linear_combination c/2

/-! Part (ii). -/

/-- `1 / (1 - x)`. -/
noncomputable def V : ℚ⟦X⟧ := (1 - X)⁻¹

lemma hV : (1 - X) * V = 1 := PowerSeries.mul_inv_cancel _ (by simp)

lemma V_pow (d : ℕ) : V ^ (d + 1) = mk fun n => ((d + n).choose d : ℚ) := by
  have h := mk_add_choose_mul_one_sub_pow_eq_one (S := ℚ) (d := d)
  calc V ^ (d + 1) = (mk fun n => ((d + n).choose d : ℚ)) * (1 - X) ^ (d + 1) * V ^ (d + 1) := by
        rw [h, one_mul]
    _ = (mk fun n => ((d + n).choose d : ℚ)) * ((1 - X) * V) ^ (d + 1) := by rw [mul_pow]; ring
    _ = _ := by rw [hV, one_pow, mul_one]

/-- The substituted series `x^2 / (1 - x)^2`. -/
noncomputable def s : ℚ⟦X⟧ := X ^ 2 * V ^ 2

lemma hs : HasSubst s := HasSubst.of_constantCoeff_zero' (by simp [s])

/-- The aerated binomial transform `G ↦ G(x^2/(1-x)^2) / (1 - x)`. -/
noncomputable def L (G : ℚ⟦X⟧) : ℚ⟦X⟧ := V * G.subst s

lemma coeff_V_s_pow (n k : ℕ) : coeff n (V * s ^ k) = (n.choose (2 * k) : ℚ) := by
  have : V * s ^ k = X ^ (2 * k) * V ^ (2 * k + 1) := by
    rw [s, mul_pow, ← pow_mul, ← pow_mul]; ring
  rw [this, coeff_X_pow_mul', V_pow]
  split_ifs with h
  · rw [coeff_mk, Nat.add_sub_cancel' h]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma coeff_s_pow (j k : ℕ) (h : j < k) : coeff j (s ^ k) = 0 := by
  rw [s, mul_pow, ← pow_mul, coeff_X_pow_mul']
  rw [if_neg (by omega)]

lemma coeff_subst_s (G : ℚ⟦X⟧) (n j : ℕ) (hj : j ≤ n) :
    coeff j (G.subst s) = ∑ k ∈ Finset.range (n + 1), coeff k G * coeff j (s ^ k) := by
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · simp [smul_eq_mul]
  · intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    by_contra hnot
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hnot
    exact hk (by rw [coeff_s_pow j k (by omega), smul_zero])

lemma coeff_L (G : ℚ⟦X⟧) (n : ℕ) :
    coeff n (L G) = ∑ k ∈ Finset.range (n + 1), (n.choose (2 * k) : ℚ) * coeff k G := by
  rw [L, coeff_mul]
  have step : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 V * coeff p.2 (G.subst s) =
      ∑ k ∈ Finset.range (n + 1), coeff k G * (coeff p.1 V * coeff p.2 (s ^ k)) := by
    intro p hp
    rw [coeff_subst_s G n p.2 (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← coeff_mul, coeff_V_s_pow, mul_comm]

lemma L_sq {G q : ℚ⟦X⟧} (h : G ^ 2 * q = 1) :
    L G ^ 2 * ((1 - X) ^ 2 * substAlgHom hs q) = 1 := by
  have h2 : substAlgHom hs (G ^ 2 * q) = 1 := by rw [h, map_one]
  rw [map_mul, map_pow, coe_substAlgHom] at h2
  calc L G ^ 2 * ((1 - X) ^ 2 * substAlgHom hs q)
      = ((1 - X) * V) ^ 2 * ((G.subst s) ^ 2 * substAlgHom hs q) := by
        rw [L, coe_substAlgHom]; ring
    _ = 1 := by rw [hV, one_pow, one_mul, coe_substAlgHom, h2]

/-- The central binomial series `1 / sqrt(1 - 4x)`. -/
noncomputable def CB : ℚ⟦X⟧ := mk fun j => (Nat.centralBinom j : ℚ)

lemma CB_ode : (1 - 4 * X) * d⁄dX ℚ CB = 2 * CB := by
  ext m
  cases m with
  | zero =>
    rw [sub_mul, map_sub, one_mul, mul_assoc, show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm,
      coeff_C_mul, coeff_zero_X_mul, show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm,
      coeff_C_mul, coeff_derivative]
    simp [CB, Nat.centralBinom]
  | succ m =>
    have hc := Nat.succ_mul_centralBinom_succ (m + 1)
    have hq : ((m + 1 + 1 : ℕ) : ℚ) * (Nat.centralBinom (m + 1 + 1) : ℚ) =
        2 * (2 * ((m + 1 : ℕ) : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) := by exact_mod_cast hc
    rw [sub_mul, map_sub, one_mul, mul_assoc, show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm,
      coeff_C_mul, coeff_succ_X_mul, show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm,
      coeff_C_mul, coeff_derivative, coeff_derivative]
    simp only [CB, coeff_mk]
    push_cast at hq ⊢
    linear_combination hq

lemma CB_sq : CB ^ 2 * (1 - 4 * X) = 1 := by
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_pow, derivative_one]
    have h4 : d⁄dX ℚ (1 - 4 * X : ℚ⟦X⟧) = -4 := by
      rw [map_sub, derivative_one, ← map_ofNat C, Derivation.leibniz, derivative_C, derivative_X]
      simp
    rw [h4]
    simp only [smul_eq_mul]
    have := CB_ode
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    linear_combination (2 * CB) * this
  · simp [CB]

lemma sum_even_odd (f : ℕ → ℚ) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), f m = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- The central trinomial coefficient as a sum: `A002426(k) = Sum_j C(k,2j) C(2j,j)`. -/
lemma A002426_eq (k : ℕ) :
    (A002426 k : ℚ) = ∑ j ∈ Finset.range (k + 1), (k.choose (2 * j) : ℚ) * Nat.centralBinom j := by
  have hpoly : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) =
      Polynomial.X + Polynomial.expand ℕ 2 (1 + Polynomial.X) := by
    simp; ring
  have hc (m : ℕ) : ((Polynomial.expand ℕ 2 (1 + Polynomial.X)) ^ m).coeff m =
      if Even m then Nat.centralBinom (m / 2) else 0 := by
    rw [← map_pow, Polynomial.coeff_expand (by norm_num), add_comm, Polynomial.coeff_X_add_one_pow]
    by_cases he : Even m
    · obtain ⟨j, rfl⟩ := he
      simp [show j + j = 2 * j by ring, Nat.centralBinom_eq_two_mul_choose]
    · rw [if_neg (by rwa [even_iff_two_dvd] at he), if_neg he]
  unfold A002426
  rw [hpoly, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (Polynomial.X ^ i * (Polynomial.expand ℕ 2 (1 + Polynomial.X)) ^ (k - i) *
        ((k.choose i : ℕ) : Polynomial ℕ)).coeff k =
      k.choose (k - i) * (if Even (k - i) then Nat.centralBinom ((k - i) / 2) else 0) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, mul_comm, Polynomial.coeff_X_pow_mul',
      if_pos hik, hc, Nat.choose_symm hik]
    simp only [Nat.cast_id]
  have hrefl := Finset.sum_range_reflect (fun m =>
    k.choose m * (if Even m then Nat.centralBinom (m / 2) else 0)) (k + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [Finset.sum_congr rfl hterm, hrefl]
  push_cast
  -- extend both sums to `range (2 * (k + 1))`
  have e1 : ∑ m ∈ Finset.range (k + 1),
      ((k.choose m : ℚ) * (if Even m then (Nat.centralBinom (m / 2) : ℚ) else 0)) =
      ∑ m ∈ Finset.range (2 * (k + 1)),
      ((k.choose m : ℚ) * (if Even m then (Nat.centralBinom (m / 2) : ℚ) else 0)) := by
    apply Finset.sum_subset
    · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
    · intro m _ hm
      simp only [Finset.mem_range, not_lt] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [e1, sum_even_odd]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hodd : ¬ Even (2 * j + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one j
  rw [if_pos (even_two_mul j), if_neg hodd, Nat.mul_div_cancel_left j (by norm_num)]
  simp

lemma T_eq : (mk fun k => (A002426 k : ℚ)) = L CB := by
  ext n
  rw [coeff_mk, coeff_L, A002426_eq]
  simp [CB]

lemma T_sq : (mk fun k => (A002426 k : ℚ)) ^ 2 * (1 - 2 * X - 3 * X ^ 2) = 1 := by
  have h := L_sq CB_sq
  rw [← T_eq] at h
  have hq : (1 - X) ^ 2 * substAlgHom hs (1 - 4 * X : ℚ⟦X⟧) = 1 - 2 * X - 3 * X ^ 2 := by
    rw [map_sub, map_one, map_mul, substAlgHom_X, map_ofNat]
    have := hV
    rw [s]
    linear_combination (-4 * X ^ 2 * ((1 - X) * V + 1)) * this
  rw [hq] at h
  exact h

lemma B_eq : (mk fun n => (nameSum n : ℚ)) = L (mk fun k => (A002426 k : ℚ)) := by
  ext n
  rw [coeff_mk, coeff_L, nameSum]
  simp

lemma B_sq : (mk fun n => (nameSum n : ℚ)) ^ 2 * R = (1 - X) ^ 2 := by
  have h := L_sq T_sq
  rw [← B_eq] at h
  have hR : R = ((1 - X) ^ 2 * substAlgHom hs (1 - 2 * X - 3 * X ^ 2 : ℚ⟦X⟧)) * (1 - X) ^ 2 := by
    rw [map_sub, map_sub, map_one, map_mul, map_mul, map_pow, substAlgHom_X, map_ofNat, map_ofNat]
    have := hV
    rw [s, R]
    linear_combination (2 * X ^ 2 * (1 - X) ^ 2 * ((1 - X) * V + 1)
      + 3 * X ^ 4 * ((1 - X) * V + 1) * (((1 - X) * V) ^ 2 + 1)) * this
  rw [hR, ← mul_assoc, h, one_mul]

theorem name_main : ∀ n : ℕ, a n = (nameSum n : ℚ) := by
  set A : ℚ⟦X⟧ := ((1 - X) * S) * R⁻¹ with hA
  have hR0 : constantCoeff R ≠ 0 := by simp [R]
  have e : A * S = 1 - X := by
    rw [hA, mul_right_comm, mul_assoc (1-X), ← pow_two, S_sq, mul_assoc, PowerSeries.mul_inv_cancel _ hR0, mul_one]
  have hA2 : A ^ 2 * R = (1 - X) ^ 2 := by rw [← S_sq, ← e]; ring
  set B : ℚ⟦X⟧ := mk fun n => (nameSum n : ℚ) with hB
  have hsq : (B - A) * (B + A) = 0 := by
    have hR : R ≠ 0 := fun h => hR0 (by rw [h, map_zero])
    have : (B ^ 2 - A ^ 2) * R = 0 := by rw [sub_mul, B_sq, hA2, sub_self]
    have := (mul_eq_zero.mp this).resolve_right hR
    linear_combination this
  have hsum : B + A ≠ 0 := by
    intro h
    have h0 := congr_arg constantCoeff h
    have hB0 : constantCoeff B = 1 := by
      rw [hB, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp [nameSum, A002426]
    have hS0 : constantCoeff S = 1 := by
      have hR1 : constantCoeff (R - 1) = 0 := by simp [R]
      have u : HasSubst (R - 1) := .of_constantCoeff_zero' hR1
      have h1 : S - 1 = (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) := by
        rw [subst_sub u, S, ← coe_substAlgHom u, map_one]
      have h2 := constantCoeff_subst_eq_zero (a := R - 1) hR1
        (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp [binomialSeries_constantCoeff])
      rw [← h1] at h2
      have h3 : constantCoeff (S - 1) = 0 := h2
      rw [map_sub, map_one, sub_eq_zero] at h3
      exact h3
    have hA0 : constantCoeff A = 1 := by
      have := congr_arg constantCoeff e
      rw [map_mul, hS0, mul_one] at this
      rw [this]; simp
    rw [map_add, hB0, hA0, map_zero] at h0
    norm_num at h0
  have hBA : B = A := sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hsum)
  intro n
  have := congr_arg (coeff n) hBA
  rw [hB, coeff_mk] at this
  rw [this]
  rfl

end A162533c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a162533_c2.main :=
  ⟨A162533c2Proof.parent_main, A162533c2Proof.name_main⟩
