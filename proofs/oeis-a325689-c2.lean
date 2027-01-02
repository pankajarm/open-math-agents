import OMAStatements.S_oeis_a325689_c2

/-!
# Proof of `oeis-a325689-c2`

Credit: `@pankajarm`; extending the parent statement and proof of `oeis-a325689` by `@cj-55m`
(PR 17414), `@Solfanbtc` (PR 32180), and `@1-13rm0d` (PR 222811).

1. The closed forms `a (2 * m + 1) + m = 2 * m^2` and `a (2 * m) + 6 * m = 2 * m^2 + 4` (`m ≥ 1`)
   are adapted from `@1-13rm0d` (PR 222811, building on `@Solfanbtc`, PR 32180), giving Barker's
   closed form for all `n ≥ 1` and `a 0 = 0`.
2. Parity case split on `n ≥ 6` yields Barker's order-5 recurrence in `ℤ` directly by `linarith`.
3. Expanding `(1 - X)^3 * (1 + X)^2 = 1 - X - 2 * X^2 + 2 * X^3 + X^4 - X^5` and checking
   degrees `0..5` directly and `n ≥ 6` by the recurrence establishes Barker's rational g.f. in
   `ℤ⟦X⟧` and `ℚ⟦X⟧`, and clearing denominators yields Jovovic's partial-fraction decomposition.
-/

namespace OMA_A325689_C2

open Finset PowerSeries OMA.S_oeis_a325689_c2

private abbrev I (n : ℕ) := Icc 1 n
private abbrev valid (n x y : ℕ) :=
  x + y < n ∧ 2 * x ≠ n ∧ 2 * y ≠ n ∧ 2 * (x + y) ≠ n

private theorem count (n a b : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (h : ∀ y, (1 ≤ y ∧ y ≤ n ∧ p y) ↔ (a ≤ y ∧ y ≤ b)) :
    (∑ y ∈ I n, if p y then 1 else 0) = b + 1 - a := by
  rw [← card_filter]
  have e : (I n).filter p = Icc a b := by
    ext y
    simpa only [I, mem_filter, mem_Icc, and_assoc] using h y
  rw [e, Nat.card_Icc]

private theorem sum_z (n x y : ℕ) :
    (∑ z ∈ I n, if x + y + z = n ∧ x ≠ y + z ∧ y ≠ x + z ∧ z ≠ x + y then 1 else 0) =
    if valid n x y then 1 else 0 := by
  unfold valid
  by_cases h : x + y < n
  · rw [sum_eq_single_of_mem (n - x - y) (mem_Icc.mpr ⟨by omega, by omega⟩)]
    · split_ifs <;> omega
    · intro b _ hb
      split_ifs <;> omega
  · rw [if_neg (by omega : ¬ (x + y < n ∧ 2 * x ≠ n ∧ 2 * y ≠ n ∧ 2 * (x + y) ≠ n))]
    apply sum_eq_zero
    intro b hb
    have := mem_Icc.mp hb
    split_ifs <;> omega

private theorem pairs (n : ℕ) :
    a n = ∑ x ∈ I n, ∑ y ∈ I n, if valid n x y then 1 else 0 := by
  rw [a, card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product]
  exact sum_congr rfl fun y _ => sum_z n x y

private theorem triangle (k : ℕ) : 2 * (∑ x ∈ I k, (k - x)) + k = k * k := by
  induction k with
  | zero => simp [I]
  | succ k ih =>
    have h : ∑ x ∈ I k, (k + 1 - x) = ∑ x ∈ I k, ((k - x) + 1) :=
      sum_congr rfl fun x hx => by have := mem_Icc.mp hx; omega
    change 2 * (∑ x ∈ Icc 1 (k + 1), (k + 1 - x)) + (k + 1) = (k + 1) * (k + 1)
    rw [sum_Icc_succ_top (show 1 ≤ k + 1 by omega), Nat.sub_self, add_zero, h, sum_add_distrib]
    simp only [sum_const, I, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at *
    nlinarith

private theorem total (n : ℕ) (hn : 1 ≤ n) :
    2 * (∑ x ∈ I n, ∑ y ∈ I n, if x + y < n then 1 else 0) + 3 * n = n * n + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h (x : ℕ) : (∑ y ∈ I (k + 1), if x + y < k + 1 then 1 else 0) = k - x :=
    (count _ 1 (k - x) _ (fun y => by omega)).trans (by omega)
  simp_rw [h]
  rw [show I (k + 1) = Icc 1 (k + 1) from rfl, sum_Icc_succ_top (show 1 ≤ k + 1 by omega)]
  have := triangle k
  simp only [Nat.sub_succ, Nat.sub_self, Nat.pred_zero, add_zero]
  nlinarith

private theorem a_odd (m : ℕ) : a (2 * m + 1) + m = 2 * (m * m) := by
  have h := total (2 * m + 1) (by omega)
  have e (x y : ℕ) : valid (2 * m + 1) x y ↔ x + y < 2 * m + 1 := by unfold valid; omega
  simp only [pairs, e]
  nlinarith

private theorem a_even (m : ℕ) (hm : 1 ≤ m) : a (2 * m) + 6 * m = 2 * (m * m) + 4 := by
  have c1 (x : ℕ) : (∑ y ∈ I (2 * m), if x = m ∧ y < m then 1 else 0) =
      if x = m then m - 1 else 0 := by
    split_ifs with h
    · exact (count _ 1 (m - 1) _ (fun y => by omega)).trans (by omega)
    · simp [h]
  have c2 (x : ℕ) : (∑ y ∈ I (2 * m), if y = m ∧ x < m then 1 else 0) =
      if x < m then 1 else 0 := by
    split_ifs with h
    · exact (count _ m m _ (fun y => by omega)).trans (by omega)
    · simp [h]
  have c3 (x : ℕ) : (∑ y ∈ I (2 * m), if x + y = m then 1 else 0) =
      if x < m then 1 else 0 := by
    split_ifs with h
    · exact (count _ (m - x) (m - x) _ (fun y => by omega)).trans (by omega)
    · exact (count _ 1 0 _ (fun y => by omega)).trans (by omega)
  have e (x) (hx : x ∈ I (2 * m)) (y) (hy : y ∈ I (2 * m)) :
      (if valid (2 * m) x y then 1 else 0) +
      ((if x = m ∧ y < m then 1 else 0) + (if y = m ∧ x < m then 1 else 0) +
        (if x + y = m then 1 else 0)) = if x + y < 2 * m then 1 else 0 := by
    have := mem_Icc.mp hx
    have := mem_Icc.mp hy
    unfold valid
    split_ifs <;> omega
  have eqn := sum_congr rfl (fun x hx => sum_congr rfl (e x hx))
  simp only [sum_add_distrib, c1, c2, c3, ← pairs] at eqn
  have b : (∑ x ∈ I (2 * m), if x < m then 1 else 0) = m - 1 :=
    (count _ 1 (m - 1) _ (fun y => by omega)).trans (by omega)
  have ha : m ∈ I (2 * m) := mem_Icc.mpr ⟨hm, by omega⟩
  simp only [b, Finset.sum_ite_eq', ha, if_true] at eqn
  have := total (2 * m) (by omega)
  have hm' : m - 1 + 1 = m := by omega
  nlinarith

private lemma a_zero : a 0 = 0 := by
  decide

private lemma part1 :
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) = -(5 + 3 * (-1) ^ n - 2 * (n : ℤ)) * ((n : ℤ) - 2) / 4) ∧
    a 0 = 0 := by
  refine ⟨?_, a_zero⟩
  intro n hn
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h := a_even m (by omega)
    zify at h
    rw [(even_two_mul m).neg_one_pow]
    refine Int.eq_ediv_of_mul_eq_left (by decide) ?_
    push_cast
    linarith
  · have h := a_odd m
    zify at h
    rw [(odd_two_mul_add_one m).neg_one_pow]
    refine Int.eq_ediv_of_mul_eq_left (by decide) ?_
    push_cast
    linarith

private lemma a_int_even (m : ℕ) (hm : 1 ≤ m) :
    (a (2 * m) : ℤ) = 2 * (m : ℤ) ^ 2 - 6 * (m : ℤ) + 4 := by
  have h := a_even m hm
  zify at h
  linarith

private lemma a_int_odd (m : ℕ) :
    (a (2 * m + 1) : ℤ) = 2 * (m : ℤ) ^ 2 - (m : ℤ) := by
  have h := a_odd m
  zify at h
  linarith

private lemma part2 : ∀ n : ℕ, 6 ≤ n →
    (a n : ℤ) =
      (a (n - 1) : ℤ) + 2 * (a (n - 2) : ℤ) - 2 * (a (n - 3) : ℤ)
        - (a (n - 4) : ℤ) + (a (n - 5) : ℤ) := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 3 ≤ m := by omega
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega,
      show 2 * m - 2 = 2 * (m - 1) by omega,
      show 2 * m - 3 = 2 * (m - 2) + 1 by omega,
      show 2 * m - 4 = 2 * (m - 2) by omega,
      show 2 * m - 5 = 2 * (m - 3) + 1 by omega,
      a_int_even m (by omega), a_int_odd (m - 1), a_int_even (m - 1) (by omega),
      a_int_odd (m - 2), a_int_even (m - 2) (by omega), a_int_odd (m - 3)]
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    have hm3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
    rw [hm1, hm2, hm3]
    ring
  · have hm : 3 ≤ m := by omega
    rw [show 2 * m + 1 - 1 = 2 * m by omega,
      show 2 * m + 1 - 2 = 2 * (m - 1) + 1 by omega,
      show 2 * m + 1 - 3 = 2 * (m - 1) by omega,
      show 2 * m + 1 - 4 = 2 * (m - 2) + 1 by omega,
      show 2 * m + 1 - 5 = 2 * (m - 2) by omega,
      a_int_odd m, a_int_even m (by omega), a_int_odd (m - 1),
      a_int_even (m - 1) (by omega), a_int_odd (m - 2), a_int_even (m - 2) (by omega)]
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    rw [hm1, hm2]
    ring

private lemma a_init :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 0 ∧ a 5 = 6 := by
  have h1 := a_odd 0
  have h2 := a_even 1 (by omega)
  have h3 := a_odd 1
  have h4 := a_even 2 (by omega)
  have h5 := a_odd 2
  norm_num at h1 h2 h3 h4 h5
  exact ⟨a_zero, by omega, by omega, by omega, by omega, by omega⟩

private lemma part3_int :
    aGFInt * ((1 - X) ^ 3 * (1 + X) ^ 2) = X ^ 3 * (1 - X + 4 * X ^ 2) := by
  have hden : ((1 - X) ^ 3 * (1 + X) ^ 2 : ℤ⟦X⟧) =
      1 - X - C 2 * X ^ 2 + C 2 * X ^ 3 + X ^ 4 - X ^ 5 := by
    simp only [map_ofNat]
    ring
  have hnum : (X ^ 3 * (1 - X + 4 * X ^ 2) : ℤ⟦X⟧) = X ^ 3 - X ^ 4 + C 4 * X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [hden, hnum]
  ext n
  have hexp :
      aGFInt * (1 - X - C 2 * X ^ 2 + C 2 * X ^ 3 + X ^ 4 - X ^ 5) =
        aGFInt - aGFInt * X - C 2 * (aGFInt * X ^ 2) + C 2 * (aGFInt * X ^ 3) +
          aGFInt * X ^ 4 - aGFInt * X ^ 5 := by
    ring
  rw [hexp]
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow]
  have hX : coeff n (aGFInt * X) = if 1 ≤ n then coeff (n - 1) aGFInt else 0 := by
    simpa [pow_one] using coeff_mul_X_pow' (p := aGFInt) (n := 1) (d := n)
  rw [hX]
  simp only [aGFInt, coeff_mk]
  rcases a_init with ⟨h0, h1, h2, h3, h4, h5⟩
  rcases n with _ | _ | _ | _ | _ | _ | k
  · simp [h0]
  · simp [h0, h1]
  · simp [h0, h1, h2]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3, h4]
  · simp [h0, h1, h2, h3, h4, h5, map_ofNat]
  · have hrec := part2 (k + 6) (by omega)
    have hge1 : 1 ≤ k + 6 := by omega
    have hge2 : 2 ≤ k + 6 := by omega
    have hge3 : 3 ≤ k + 6 := by omega
    have hge4 : 4 ≤ k + 6 := by omega
    have hge5 : 5 ≤ k + 6 := by omega
    simp only [hge1, hge2, hge3, hge4, hge5, ↓reduceIte, coeff_C,
      show k + 6 ≠ 3 by omega, show k + 6 ≠ 4 by omega, show k + 6 - 5 ≠ 0 by omega]
    linarith

private lemma part3_rat_mul :
    aGF * ((1 - X) ^ 3 * (1 + X) ^ 2) = X ^ 3 * (1 - X + 4 * X ^ 2) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℚ)) part3_int
  have hG : PowerSeries.map (Int.castRingHom ℚ) aGFInt = aGF := by
    ext n
    simp [aGFInt, aGF]
  simpa [hG, map_mul, map_sub, map_add, map_pow, map_one, map_ofNat] using hmap

private lemma part3 :
    aGFInt * ((1 - X) ^ 3 * (1 + X) ^ 2) = X ^ 3 * (1 - X + 4 * X ^ 2) ∧
    aGF = (X ^ 3 * (1 - X + 4 * X ^ 2)) * ((1 - X) ^ 3 * (1 + X) ^ 2 : ℚ⟦X⟧)⁻¹ := by
  refine ⟨part3_int, ?_⟩
  have hden : constantCoeff ((1 - X) ^ 3 * (1 + X) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    simp
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hden).mpr part3_rat_mul

private lemma part4 :
    aGF = X ^ 3 * ((1 - X) ^ 3 : ℚ⟦X⟧)⁻¹ - 3 * X ^ 4 * ((1 - X ^ 2) ^ 2 : ℚ⟦X⟧)⁻¹ := by
  set D1 : ℚ⟦X⟧ := (1 - X) ^ 3
  set D2 : ℚ⟦X⟧ := (1 - X ^ 2) ^ 2
  have hD1 : constantCoeff D1 ≠ 0 := by simp [D1]
  have hD2 : constantCoeff D2 ≠ 0 := by simp [D2]
  have h1 : D1 * D1⁻¹ = 1 := PowerSeries.mul_inv_cancel D1 hD1
  have h2 : D2 * D2⁻¹ = 1 := PowerSeries.mul_inv_cancel D2 hD2
  have hD12 : D1 * (1 + X) ^ 2 = (1 - X) * D2 := by
    simp only [D1, D2]; ring
  have hmul_ne : ((1 - X) ^ 3 * (1 + X) ^ 2 : ℚ⟦X⟧) ≠ 0 :=
    ne_of_apply_ne constantCoeff (by simp)
  apply mul_right_cancel₀ hmul_ne
  rw [part3_rat_mul]
  have hL :
      (X ^ 3 * D1⁻¹ - 3 * X ^ 4 * D2⁻¹) * (D1 * (1 + X) ^ 2) =
        X ^ 3 * (1 + X) ^ 2 - 3 * X ^ 4 * (1 - X) := by
    linear_combination
      (X ^ 3 * (1 + X) ^ 2) * h1 - (3 * X ^ 4 * (1 - X)) * h2 - (3 * X ^ 4 * D2⁻¹) * hD12
  change X ^ 3 * (1 - X + 4 * X ^ 2) = (X ^ 3 * D1⁻¹ - 3 * X ^ 4 * D2⁻¹) * (D1 * (1 + X) ^ 2)
  rw [hL]
  ring

end OMA_A325689_C2

theorem OMA.solution : type_of% @OMA.S_oeis_a325689_c2.main :=
  ⟨OMA_A325689_C2.part1, OMA_A325689_C2.part2, OMA_A325689_C2.part3, OMA_A325689_C2.part4⟩
