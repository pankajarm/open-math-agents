import OMAStatements.S_oeis_a174169_c2

/-!
Proof of OMA.S_oeis_a174169_c2.main.
Credit: @pankajarm (corrected edition oeis-a174169-c2).
The differential-equation proof of Mathar's order-4 recurrence from the quadratic generating
function equation is adapted from `proofs/oeis-a174169.lean` on upstream main by @rexmhall09
(PR 30374; parent statement PR 16560 by @vivanpoddar), as shortened by @hodgen-ai (PR 61581)
and @Ixionnyu (PR 402819).
-/

namespace OMA.P_oeis_a174169_c2

open PowerSeries Finset OMA.S_oeis_a174169_c2

private def inv1p3X2 : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if n % 2 = 0 then (-3 : ℤ) ^ (n / 2) else 0

private lemma inv1p3X2_mul : (1 + 3 * X ^ 2) * inv1p3X2 = 1 := by
  ext n
  have h1 : (1 + 3 * X ^ 2) * inv1p3X2 = inv1p3X2 + C (3 : ℤ) * (X * (X * inv1p3X2)) := by
    simp only [map_ofNat]; ring
  rw [h1]
  match n with
  | 0 => simp [inv1p3X2]
  | 1 =>
    simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, inv1p3X2, coeff_mk,
      coeff_one]
    norm_num
  | m + 2 =>
    simp only [map_add, coeff_C_mul, coeff_succ_X_mul, inv1p3X2, coeff_mk, coeff_one,
      Nat.succ_ne_zero, ite_false]
    have hmod : (m + 2) % 2 = m % 2 := by omega
    rw [hmod]
    split_ifs with hm
    · rw [show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ]
      ring
    · ring

private lemma hockey_stick (d m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (d + j).choose j = (d + 1 + m).choose m := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ihm, show d + 1 + (m + 1) = (d + 1 + m) + 1 by omega,
      Nat.choose_succ_succ, show d + (m + 1) = d + 1 + m by omega]

private lemma coeff_inv1p3X2_pow (d n : ℕ) :
    coeff n (inv1p3X2 ^ (d + 1)) =
      if n % 2 = 0 then (-3 : ℤ) ^ (n / 2) * ((d + n / 2).choose (n / 2) : ℤ) else 0 := by
  induction d generalizing n with
  | zero =>
    simp [inv1p3X2]
  | succ d ih =>
    rw [pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        coeff a (inv1p3X2 ^ (d + 1)) * coeff b inv1p3X2)]
    split_ifs with hn
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
      have hdiv : 2 * q / 2 = q := by omega
      rw [hdiv]
      have hsum : ∑ j ∈ Finset.range (2 * q + 1),
            coeff j (inv1p3X2 ^ (d + 1)) * coeff (2 * q - j) inv1p3X2 =
          ∑ r ∈ Finset.range (q + 1),
            (-3 : ℤ) ^ q * ((d + r).choose r : ℤ) := by
        have hstep : ∀ s : ℕ, s ≤ q →
            ∑ j ∈ Finset.range (2 * s + 1),
              coeff j (inv1p3X2 ^ (d + 1)) * coeff (2 * q - j) inv1p3X2 =
            ∑ r ∈ Finset.range (s + 1), (-3 : ℤ) ^ q * ((d + r).choose r : ℤ) := by
          intro s hs
          induction s with
          | zero =>
            simp only [mul_zero, zero_add, Finset.sum_range_one, tsub_zero]
            rw [ih 0]
            simp [inv1p3X2, show 2 * q / 2 = q by omega]
          | succ s ihs =>
            rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ, ihs (by omega)]
            have hodd : coeff (2 * s + 1) (inv1p3X2 ^ (d + 1)) = 0 := by
              rw [ih (2 * s + 1), if_neg (by omega)]
            have heven1 : coeff (2 * s + 2) (inv1p3X2 ^ (d + 1)) =
                (-3 : ℤ) ^ (s + 1) * ((d + (s + 1)).choose (s + 1) : ℤ) := by
              rw [ih (2 * s + 2), if_pos (by omega), show (2 * s + 2) / 2 = s + 1 by omega]
            have heven2 : coeff (2 * q - (2 * s + 2)) inv1p3X2 = (-3 : ℤ) ^ (q - (s + 1)) := by
              simp only [inv1p3X2, coeff_mk]
              rw [if_pos (by omega), show (2 * q - (2 * s + 2)) / 2 = q - (s + 1) by omega]
            rw [hodd, zero_mul, add_zero, heven1, heven2]
            conv_rhs => rw [Finset.sum_range_succ]
            have hpow : (-3 : ℤ) ^ (s + 1) * (-3 : ℤ) ^ (q - (s + 1)) = (-3 : ℤ) ^ q := by
              rw [← pow_add, Nat.add_sub_cancel' hs]
            congr 1
            rw [mul_right_comm, hpow]
        exact hstep q le_rfl
      rw [hsum, ← Finset.mul_sum]
      congr 1
      exact_mod_cast hockey_stick d q
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih j]
      simp only [inv1p3X2, coeff_mk]
      by_cases hj2 : j % 2 = 0
      · have hnj : (n - j) % 2 ≠ 0 := by omega
        rw [if_neg hnj, mul_zero]
      · rw [if_neg hj2, zero_mul]

private lemma coeff_X_pow_mul_self (j n : ℕ) (r : ℤ⟦X⟧) :
    coeff n (X ^ j * r) = if j ≤ n then coeff (n - j) r else 0 := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero =>
      rw [pow_succ', mul_assoc, coeff_zero_X_mul]
      simp
    | succ n =>
      rw [pow_succ', mul_assoc, coeff_succ_X_mul, ih n]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private lemma coeff_cheb_trunc (N n : ℕ) (hn : n ≤ N) :
    coeff n (inv1p3X2 * ∑ m ∈ Finset.range (N + 1), C (motzkin m) * (X * inv1p3X2) ^ m) =
      chebMotzkin n := by
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ m : ℕ,
      coeff n (inv1p3X2 * (C (motzkin m) * (X * inv1p3X2) ^ m)) =
        if m ≤ n ∧ (n - m) % 2 = 0 then
          (-3 : ℤ) ^ ((n - m) / 2) * ((m + (n - m) / 2).choose ((n - m) / 2) : ℤ) * motzkin m
        else 0 := by
    intro m
    have hrew : inv1p3X2 * (C (motzkin m) * (X * inv1p3X2) ^ m) =
        C (motzkin m) * (X ^ m * inv1p3X2 ^ (m + 1)) := by
      rw [mul_pow, pow_succ]; ring
    rw [hrew, coeff_C_mul, coeff_X_pow_mul_self]
    by_cases hmn : m ≤ n
    · rw [if_pos hmn, coeff_inv1p3X2_pow]
      by_cases hmod : (n - m) % 2 = 0
      · rw [if_pos hmod, if_pos ⟨hmn, hmod⟩]; ring
      · rw [if_neg hmod, if_neg (by tauto), mul_zero]
    · rw [if_neg hmn, mul_zero, if_neg (by tauto)]
  simp_rw [hterm]
  unfold chebMotzkin
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ => (n - m) / 2) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    exact Finset.mem_range.mpr (by omega)
  · intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hm1 hm2
    omega
  · intro k hk
    have hk_le : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨n - 2 * k, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    have h1 : m + (n - m) / 2 = n - (n - m) / 2 := by omega
    have h2 : n - 2 * ((n - m) / 2) = m := by omega
    rw [h1, h2]

private lemma chebMotzkin_gf :
    (1 - X + 3 * X ^ 2) * PowerSeries.mk chebMotzkin =
      1 + X ^ 2 * PowerSeries.mk chebMotzkin ^ 2 := by
  set G : ℤ⟦X⟧ := PowerSeries.mk chebMotzkin
  set u : ℤ⟦X⟧ := X * inv1p3X2
  ext n
  let Q : ℤ⟦X⟧ := ∑ m ∈ Finset.range (n + 1), C (motzkin m) * u ^ m
  let P : ℤ⟦X⟧ := inv1p3X2 * Q
  have hPG : ∀ r ≤ n, coeff r P = coeff r G := by
    intro r hr
    simp only [P, Q, G, coeff_mk]
    exact coeff_cheb_trunc n r hr
  have hcoeff_eq : ∀ A : ℤ⟦X⟧,
      coeff n (A * G) = coeff n (A * P) := by
    intro A
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : p.2 ≤ n := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      omega
    rw [hPG p.2 hp2]
  have hcoeff_sq : coeff n (X ^ 2 * G ^ 2) = coeff n (X ^ 2 * P ^ 2) := by
    have hsq : ∀ r ≤ n, coeff r (G * G) = coeff r (P * P) := by
      intro r hr
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp12 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [hPG p.1 (by omega), hPG p.2 (by omega)]
    rw [sq G, sq P, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp12 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hsq p.2 (by omega)]
  rw [hcoeff_eq, map_add, hcoeff_sq, ← map_add]
  have hQ_eq : ∀ r ≤ n, coeff r (Q - (1 + u * Q + u ^ 2 * Q ^ 2)) = 0 := by
    intro r hr
    let p : Polynomial ℤ := ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (motzkin m)
    let ev : Polynomial ℤ →+* ℤ⟦X⟧ := Polynomial.eval₂RingHom PowerSeries.C u
    have hev_p : ev p = Q := by
      simp only [ev, p, Q, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    have hp_coeff : ∀ m : ℕ, p.coeff m = if m ≤ n then motzkin m else 0 := by
      intro m
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hmn : m ≤ n
      · rw [if_pos hmn, Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; simp [hjm]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))).elim
      · rw [if_neg hmn]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j ≠ m := by
          have := Finset.mem_range.mp hj
          omega
        simp [hjm]
    let q : Polynomial ℤ := p - (1 + Polynomial.X * p + Polynomial.X ^ 2 * p ^ 2)
    have hq_coeff : ∀ m ≤ n, q.coeff m = 0 := by
      intro m hm
      have hq_rew : q = p - (1 + p * Polynomial.X + p * p * Polynomial.X ^ 2) := by
        simp only [q]; ring
      rw [hq_rew]
      match m with
      | 0 =>
        simp [Polynomial.coeff_one, hp_coeff, motzkin]
      | 1 =>
        simp [Polynomial.coeff_one, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_pow', hp_coeff, hm, motzkin]
      | k + 2 =>
        have hk1 : k + 1 ≤ n := by omega
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
          Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_pow', hp_coeff, hm, hk1,
          Nat.succ_ne_zero, ite_false, ite_true, zero_add, show 2 ≤ k + 2 by omega,
          Nat.add_sub_cancel]
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range, motzkin]
        have hsum : ∑ i : Fin (k + 1), p.coeff i.1 * p.coeff (k - i.1) =
            ∑ i : Fin (k + 1), motzkin i.1 * motzkin (k - i.1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hp_coeff, hp_coeff, if_pos (by omega), if_pos (by omega)]
        rw [hsum]
        ring
    have hev_q : ev q = Q - (1 + u * Q + u ^ 2 * Q ^ 2) := by
      simp only [q, map_sub, map_add, map_one, map_mul, map_pow, hev_p, ev,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [← hev_q, q.as_sum_support, map_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm_gt : n < m := by
      by_contra hle
      push Not at hle
      exact Polynomial.mem_support_iff.mp hm (hq_coeff m hle)
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, coeff_C_mul]
    have hu_pow : u ^ m = X ^ m * inv1p3X2 ^ m := by simp only [u, mul_pow]
    rw [hu_pow, coeff_X_pow_mul_self, if_neg (by omega), mul_zero]
  have hrel : (1 - X + 3 * X ^ 2) * P - (1 + X ^ 2 * P ^ 2) =
      Q - (1 + u * Q + u ^ 2 * Q ^ 2) := by
    simp only [P, u]
    linear_combination Q * inv1p3X2_mul
  have hzero : coeff n ((1 - X + 3 * X ^ 2) * P - (1 + X ^ 2 * P ^ 2)) = 0 := by
    rw [hrel]
    exact hQ_eq n le_rfl
  rw [map_sub] at hzero
  linarith

private lemma chebMotzkin_eq_a (n : ℕ) : chebMotzkin n = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hgf := chebMotzkin_gf
    have hrew : PowerSeries.mk chebMotzkin =
        1 + X * PowerSeries.mk chebMotzkin - C (3 : ℤ) * (X * (X * PowerSeries.mk chebMotzkin)) +
          X * (X * (PowerSeries.mk chebMotzkin * PowerSeries.mk chebMotzkin)) := by
      simp only [map_ofNat]
      linear_combination hgf
    match n with
    | 0 => simp [chebMotzkin, motzkin, a]
    | 1 => simp [chebMotzkin, motzkin, a]
    | m + 2 =>
      have hc := congrArg (coeff (m + 2)) hrew
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_one,
        Nat.succ_ne_zero, ite_false, zero_add] at hc
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range] at hc
      simp only [coeff_mk] at hc
      rw [a, hc, ih (m + 1) (by omega), ih m (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih k.val (by omega), ih (m - k.val) (by omega)]

private lemma mathar_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 2) * chebMotzkin n - (2 * (n : ℤ) + 1) * chebMotzkin (n - 1) +
      3 * ((n : ℤ) - 1) * chebMotzkin (n - 2) +
      3 * (5 - 2 * (n : ℤ)) * chebMotzkin (n - 3) +
      9 * ((n : ℤ) - 4) * chebMotzkin (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  set F : ℤ⟦X⟧ := PowerSeries.mk chebMotzkin
  have hW : F = 1 + X * (F + X * (F * F - F - F - F)) := by
    linear_combination chebMotzkin_gf
  have h := congr(d⁄dX ℤ $hW)
  simp at h
  let U := d⁄dX ℤ (X * F)
  have E := congr(coeff (m + 4) $(show X * (2 • U + F + X * (X * (6 • U - 3 • F + X * (9 • F - 9 • U)) - 3 • U)) - F - U = 6 • X ^ 2 - 1 - 1 by
    simp [U]
    linear_combination (-X + X ^ 2 - 3 * X ^ 3 + 2 * X ^ 3 * F) * h +
      (-2 + 6 * X ^ 2 - 4 * X ^ 3 * d⁄dX ℤ F - 4 * X ^ 2 * F) * hW))
  simp [U, F, coeff_derivative, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
  linarith

end OMA.P_oeis_a174169_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a174169_c2.main :=
  ⟨OMA.P_oeis_a174169_c2.chebMotzkin_eq_a,
   OMA.P_oeis_a174169_c2.chebMotzkin_gf,
   OMA.P_oeis_a174169_c2.mathar_rec⟩
