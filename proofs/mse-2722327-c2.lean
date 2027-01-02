import OMAStatements.S_mse_2722327_c2

open Filter Finset MeasureTheory Set Real Complex
open OMA.S_mse_2722327_c2

namespace OMA.S_mse_2722327_c2_Proof

private lemma t_two_mul (i : ℕ) : t (2 * i) = t i := by
  rcases i with _ | i
  · rfl
  · have h : 2 * (i + 1) = (2 * i + 1) + 1 := by ring
    rw [h, t]
    have h2 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
    rw [h2, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, pow_mul]
    simp

private lemma t_two_mul_add_one (i : ℕ) : t (2 * i + 1) = -t i := by
  rw [t]
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [h2, pow_succ, pow_mul]
  simp

private lemma t_shift (n : ℕ) : ∀ k < 2 ^ n, t (2 ^ n + k) = -t k := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    norm_num [t]
  | succ n ih =>
    intro k hk
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have hi : i < 2 ^ n := by rw [pow_succ] at hk; omega
      rw [show 2 ^ (n + 1) + 2 * i = 2 * (2 ^ n + i) by ring, t_two_mul, t_two_mul, ih i hi]
    · have hi : i < 2 ^ n := by rw [pow_succ] at hk; omega
      rw [show 2 ^ (n + 1) + (2 * i + 1) = 2 * (2 ^ n + i) + 1 by ring,
        t_two_mul_add_one, t_two_mul_add_one, ih i hi]

private lemma norm_t_eq_one (k : ℕ) : ‖(t k : ℂ)‖ = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · simp [t]
    · rw [t]
      have hlt : (k + 1) / 2 < k + 1 := by omega
      push_cast
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ih _ hlt]

private lemma prouhet (n : ℕ) : ∀ j < n, ∑ k ∈ range (2 ^ n), t k * (k : ℤ) ^ j = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [pow_succ, mul_two, sum_range_add]
    have h2 : ∑ k ∈ range (2 ^ n), t (2 ^ n + k) * ((2 ^ n + k : ℕ) : ℤ) ^ j =
        -∑ i ∈ range (j + 1), ((2 : ℤ) ^ n) ^ (j - i) * (j.choose i : ℤ) *
          ∑ k ∈ range (2 ^ n), t k * (k : ℤ) ^ i := by
      simp_rw [mul_sum]
      rw [sum_comm, ← sum_neg_distrib]
      apply sum_congr rfl
      intro k hk
      rw [t_shift n k (mem_range.mp hk)]
      push_cast
      rw [add_comm, add_pow, mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [h2, sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self]
    have h3 : ∑ i ∈ range j, ((2 : ℤ) ^ n) ^ (j - i) * (j.choose i : ℤ) *
        ∑ k ∈ range (2 ^ n), t k * (k : ℤ) ^ i = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [ih i (by have := mem_range.mp hi; omega), mul_zero]
    rw [h3]
    push_cast
    ring

private lemma conjunct1 : ∀ m : ℕ, 0 < m →
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Ico 1 (2 ^ n), (t k : ℂ) * (k : ℂ) ^ (m : ℂ))
      atTop (nhds 0) := by
  intro m hm
  apply tendsto_atTop_of_eventually_const (i₀ := m + 1)
  intro n hn
  have hpos : 0 < 2 ^ n := by positivity
  have key := prouhet n m (by omega)
  have e : ∑ k ∈ Ico 1 (2 ^ n), (t k : ℂ) * (k : ℂ) ^ (m : ℂ) =
      ((∑ k ∈ range (2 ^ n), t k * (k : ℤ) ^ m : ℤ) : ℂ) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hpos]
    push_cast
    simp only [Complex.cpow_natCast]
    simp [zero_pow (Nat.pos_iff_ne_zero.mp hm)]
  rw [e, key]
  simp

private noncomputable def partialL (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Ico 1 (2 ^ n), (t k : ℂ) * (k : ℂ) ^ z

private noncomputable def partialF (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ n), (t k : ℂ) * ((k + 1 : ℕ) : ℂ) ^ z

private noncomputable def D (n : ℕ) (b : ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ n), (t k : ℂ) * ((b + (k : ℝ) : ℝ) : ℂ) ^ z

private lemma D_zero (b : ℝ) (z : ℂ) : D 0 b z = (b : ℂ) ^ z := by
  simp [D, t]

private lemma D_succ (n : ℕ) (b : ℝ) (z : ℂ) :
    D (n + 1) b z = D n b z - D n (b + (2 ^ n : ℝ)) z := by
  unfold D
  rw [pow_succ, mul_two, sum_range_add]
  have h2 : ∑ k ∈ range (2 ^ n), (t (2 ^ n + k) : ℂ) *
      ((b + ((2 ^ n + k : ℕ) : ℝ) : ℝ) : ℂ) ^ z =
      -∑ k ∈ range (2 ^ n), (t k : ℂ) * (((b + (2 ^ n : ℝ)) + (k : ℝ) : ℝ) : ℂ) ^ z := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun k hk => ?_)
    rw [t_shift n k (mem_range.mp hk)]
    push_cast
    rw [show (b : ℂ) + (2 ^ n + (k : ℂ)) = (b : ℂ) + 2 ^ n + (k : ℂ) by ring]
    ring
  rw [h2, sub_eq_add_neg]

private lemma hasDerivAt_D (n : ℕ) {b : ℝ} (hb : 0 < b) (z : ℂ) :
    HasDerivAt (fun x : ℝ => D n x z) (z * D n b (z - 1)) b := by
  unfold D
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      HasDerivAt (fun x : ℝ => (t k : ℂ) * ((x + (k : ℝ) : ℝ) : ℂ) ^ z)
        ((t k : ℂ) * (z * ((b + (k : ℝ) : ℝ) : ℂ) ^ (z - 1))) b := by
    intro k _
    have hpos : 0 < b + (k : ℝ) := by positivity
    have hcpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ z) (z * ((b + (k : ℝ) : ℝ) : ℂ) ^ (z - 1))
        (b + (k : ℝ)) :=
      (Complex.hasStrictDerivAt_cpow_const
        (Complex.ofReal_mem_slitPlane.mpr hpos)).hasDerivAt.comp_ofReal
    have hadd : HasDerivAt (fun x : ℝ => x + (k : ℝ)) 1 b := (hasDerivAt_id b).add_const (k : ℝ)
    have hcomp := hcpow.scomp b hadd
    simp only [one_smul] at hcomp
    exact hcomp.const_mul (t k : ℂ)
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rw [mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  ring

private lemma tri_add_self (n : ℕ) : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
  have hev : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  rcases hev with ⟨m, hm⟩
  have h1 : n * (n - 1) / 2 = m := by omega
  have h2 : (n + 1) * n = 2 * (m + n) := by
    cases n with
    | zero => simp at hm; omega
    | succ k =>
      have : (k + 1) * k = m + m := by simpa using hm
      nlinarith
  omega

private lemma tri_add_compl (n : ℕ) : n * (n - 1) / 2 + n * (n + 1) / 2 = n * n := by
  have hev1 : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  have hev2 : Even (n * (n + 1)) := by
    simpa [mul_comm] using Nat.even_mul_pred_self (n + 1)
  rcases hev1 with ⟨a, ha⟩
  rcases hev2 with ⟨b, hb⟩
  have h1 : n * (n - 1) / 2 = a := by omega
  have h2 : n * (n + 1) / 2 = b := by omega
  have h3 : n * (n - 1) + n * (n + 1) = 2 * (n * n) := by
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

private lemma norm_D_le (n : ℕ) :
    ∀ (m : ℕ) (b : ℝ) (z : ℂ) (R : ℝ),
      1 ≤ b → 0 ≤ R → z.re + (m : ℝ) ≤ R →
      ‖D n b z‖ ≤
        (2 : ℝ) ^ (n * (n - 1) / 2) *
        (∏ j ∈ Finset.range n, ‖z - (j : ℂ)‖) *
        (b + (2 ^ n : ℝ)) ^ R *
        b ^ (-(n + m : ℝ)) := by
  induction n with
  | zero =>
    intro m b z R hb hR hre
    rw [D_zero]
    have hbpos : 0 < b := by linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hbpos]
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, Finset.prod_range_zero, one_mul,
      Nat.cast_zero, zero_add]
    have hsplit : b ^ z.re = b ^ (z.re + (m : ℝ)) * b ^ (-(m : ℝ)) := by
      rw [← Real.rpow_add hbpos]
      congr 1
      ring
    rw [hsplit]
    have h1 : b ^ (z.re + (m : ℝ)) ≤ b ^ R := Real.rpow_le_rpow_of_exponent_le hb hre
    have h2 : b ^ R ≤ (b + 1) ^ R := Real.rpow_le_rpow hbpos.le (by linarith) hR
    exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (Real.rpow_nonneg hbpos.le _)
  | succ n ih =>
    intro m b z R hb hR hre
    rw [D_succ, ← neg_sub, norm_neg]
    let C : ℝ :=
      ‖z‖ * ((2 : ℝ) ^ (n * (n - 1) / 2) *
        (∏ j ∈ Finset.range n, ‖(z - 1) - (j : ℂ)‖) *
        (b + (2 ^ (n + 1) : ℝ)) ^ R *
        b ^ (-(n + (m + 1 : ℕ) : ℝ)))
    have hbd : ∀ x ∈ Set.Icc b (b + (2 ^ n : ℝ)), ‖z * D n x (z - 1)‖ ≤ C := by
      intro x hx
      have hxb : 1 ≤ x := le_trans hb hx.1
      have hxpos : 0 < x := by linarith
      have hbpos : 0 < b := by linarith
      have hre' : (z - 1).re + ((m + 1 : ℕ) : ℝ) ≤ R := by
        simp only [Complex.sub_re, Complex.one_re, Nat.cast_add, Nat.cast_one]
        linarith
      have hih := ih (m + 1) x (z - 1) R hxb hR hre'
      have hx1 : x + (2 ^ n : ℝ) ≤ b + (2 ^ (n + 1) : ℝ) := by
        have h2p : (2 ^ (n + 1) : ℝ) = (2 ^ n : ℝ) + (2 ^ n : ℝ) := by ring
        linarith [hx.2]
      have hx_rpow : (x + (2 ^ n : ℝ)) ^ R ≤ (b + (2 ^ (n + 1) : ℝ)) ^ R :=
        Real.rpow_le_rpow (by positivity) hx1 hR
      have hx_neg : x ^ (-(n + (m + 1 : ℕ) : ℝ)) ≤ b ^ (-(n + (m + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hxpos.le, Real.rpow_neg hbpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hbpos _)
          (Real.rpow_le_rpow hbpos.le hx.1 (by positivity))
      have hprod_nonneg : 0 ≤ (2 : ℝ) ^ (n * (n - 1) / 2) *
          (∏ j ∈ Finset.range n, ‖(z - 1) - (j : ℂ)‖) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      have hD_le : ‖D n x (z - 1)‖ ≤
          (2 : ℝ) ^ (n * (n - 1) / 2) *
          (∏ j ∈ Finset.range n, ‖(z - 1) - (j : ℂ)‖) *
          (b + (2 ^ (n + 1) : ℝ)) ^ R *
          b ^ (-(n + (m + 1 : ℕ) : ℝ)) := by
        calc ‖D n x (z - 1)‖
            ≤ (2 : ℝ) ^ (n * (n - 1) / 2) *
              (∏ j ∈ Finset.range n, ‖(z - 1) - (j : ℂ)‖) *
              (x + (2 ^ n : ℝ)) ^ R *
              x ^ (-(n + (m + 1 : ℕ) : ℝ)) := hih
          _ ≤ (2 : ℝ) ^ (n * (n - 1) / 2) *
              (∏ j ∈ Finset.range n, ‖(z - 1) - (j : ℂ)‖) *
              (b + (2 ^ (n + 1) : ℝ)) ^ R *
              x ^ (-(n + (m + 1 : ℕ) : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hxpos.le _)
              exact mul_le_mul_of_nonneg_left hx_rpow hprod_nonneg
          _ ≤ (2 : ℝ) ^ (n * (n - 1) / 2) *
              (∏ j ∈ Finset.range n, ‖(z - 1) - (j : ℂ)‖) *
              (b + (2 ^ (n + 1) : ℝ)) ^ R *
              b ^ (-(n + (m + 1 : ℕ) : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hx_neg
                (mul_nonneg hprod_nonneg (Real.rpow_nonneg (by positivity) _))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hD_le (norm_nonneg z)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => D n x z) (f' := fun x : ℝ => z * D n x (z - 1))
      (s := Set.Icc b (b + (2 ^ n : ℝ))) (C := C)
      (fun x hx => (hasDerivAt_D n (by linarith [hx.1]) z).hasDerivWithinAt)
      hbd
      (convex_Icc _ _)
      ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
      ⟨le_add_of_nonneg_right (by positivity), le_rfl⟩
    have hnorm_sub : ‖(b + (2 ^ n : ℝ)) - b‖ = (2 : ℝ) ^ n := by
      rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm_sub] at hmvt
    refine le_trans hmvt (le_of_eq ?_)
    have hprod_shift : ∏ j ∈ Finset.range (n + 1), ‖z - (j : ℂ)‖ =
        ‖z‖ * ∏ j ∈ Finset.range n, ‖(z - 1) - (j : ℂ)‖ := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      congr 1
      ring
    have htri : (2 : ℝ) ^ (n * (n - 1) / 2) * (2 : ℝ) ^ n = (2 : ℝ) ^ ((n + 1) * n / 2) := by
      rw [← pow_add, tri_add_self]
    have hexp_eq : -((n + 1 : ℕ) + m : ℝ) = -(n + (m + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    dsimp [C]
    rw [hprod_shift, hexp_eq, ← htri]
    ring

private lemma linear_le_pow_two_aux : ∀ k : ℕ, 5 * k + 10 ≤ 16 * 2 ^ k := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma linear_shift_le_pow_two (K d : ℕ) :
    5 * K + 10 + 2 * d ≤ 16 * 2 ^ K * 2 ^ d := by
  induction d with
  | zero =>
    simpa using linear_le_pow_two_aux K
  | succ d ih =>
    have hmul : 16 * 2 ^ K * 2 ^ (d + 1) = 2 * (16 * 2 ^ K * 2 ^ d) := by
      rw [pow_succ]
      ring
    omega

private lemma norm_D_le_geom {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 4 * (Nat.ceil R + 1) + 10 ≤ n) {b : ℝ}
    (hb_lo : (2 ^ n : ℝ) ≤ b) (hb_hi : b ≤ (2 ^ n : ℝ) + 1)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D n b z‖ ≤ (2 : ℝ) ^ (2 * R) * (1 / 2 : ℝ) ^ n := by
  have hb1 : 1 ≤ b := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hb_lo
  have hre : z.re + (0 : ℕ) ≤ R := by
    simp only [Nat.cast_zero, add_zero]
    exact le_trans (Complex.re_le_norm z) hz
  have hmain := norm_D_le n 0 b z R hb1 hR hre
  simp only [Nat.cast_zero, add_zero] at hmain
  have hprod : ∏ j ∈ Finset.range n, ‖z - (j : ℂ)‖ ≤ (R + (n : ℝ)) ^ n := by
    calc ∏ j ∈ Finset.range n, ‖z - (j : ℂ)‖
        ≤ ∏ _j ∈ Finset.range n, (R + (n : ℝ)) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j hj => ?_)
          have hjlt : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hj))
          calc ‖z - (j : ℂ)‖
              ≤ ‖z‖ + ‖(j : ℂ)‖ := norm_sub_le z (j : ℂ)
            _ = ‖z‖ + (j : ℝ) := by rw [Complex.norm_natCast]
            _ ≤ R + (n : ℝ) := by linarith
      _ = (R + (n : ℝ)) ^ n := by simp
  have hb_add : b + (2 ^ n : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by ring
    linarith
  have hbrpow : (b + (2 ^ n : ℝ)) ^ R ≤ (2 : ℝ) ^ (2 * R) * ((2 : ℝ) ^ R) ^ n := by
    calc (b + (2 ^ n : ℝ)) ^ R
        ≤ ((2 : ℝ) ^ (n + 2)) ^ R := Real.rpow_le_rpow (by positivity) hb_add hR
      _ = ((2 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ n) ^ R := by congr 1; ring
      _ = ((2 : ℝ) ^ (2 : ℕ)) ^ R * ((2 : ℝ) ^ n) ^ R :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * R) * ((2 : ℝ) ^ R) ^ n := by
          have h1 : ((2 : ℝ) ^ (2 : ℕ)) ^ R = (2 : ℝ) ^ (2 * R) := by
            rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
            norm_num
          have h2 : ((2 : ℝ) ^ n) ^ R = ((2 : ℝ) ^ R) ^ n := by
            rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
              mul_comm (n : ℝ) R, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [h1, h2]
  have hbneg : b ^ (-(n : ℝ)) ≤ ((2 : ℝ) ^ (n * n))⁻¹ := by
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
    have hpow : (2 : ℝ) ^ (n * n) ≤ b ^ n := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hb_lo n
    exact inv_anti₀ (by positivity) hpow
  set K : ℕ := Nat.ceil R + 1
  have hRK : R ≤ (K : ℝ) := by
    have := Nat.le_ceil R
    push_cast [K]
    linarith
  set p : ℕ := (n - 1) / 2
  have hp_ge : 2 * K + 4 ≤ p := by omega
  have hstep_base : (R + (n : ℝ)) * (2 : ℝ) ^ R ≤ (2 : ℝ) ^ p := by
    have hRn : R + (n : ℝ) ≤ (K + 2 * p + 2 : ℕ) := by
      have hn_le : n ≤ 2 * p + 2 := by omega
      push_cast
      have : (n : ℝ) ≤ 2 * (p : ℝ) + 2 := by exact_mod_cast hn_le
      linarith
    have h2R : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ K := by
      rw [← Real.rpow_natCast (2 : ℝ) K]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hRK
    have hlin_nat : K + 2 * p + 2 ≤ 2 ^ (p - K) := by
      set d : ℕ := p - (2 * K + 4)
      have hp_eq : p = 2 * K + 4 + d := by omega
      have hsub_eq : p - K = K + 4 + d := by omega
      rw [hsub_eq, hp_eq]
      have hpow_eq : 2 ^ (K + 4 + d) = 16 * 2 ^ K * 2 ^ d := by
        rw [pow_add, pow_add]
        norm_num
        ring
      rw [hpow_eq]
      have hls := linear_shift_le_pow_two K d
      omega
    have hlin_r : ((K + 2 * p + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (p - K) := by exact_mod_cast hlin_nat
    calc (R + (n : ℝ)) * (2 : ℝ) ^ R
        ≤ ((K + 2 * p + 2 : ℕ) : ℝ) * (2 : ℝ) ^ K :=
          mul_le_mul hRn h2R (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ (p - K) * (2 : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right hlin_r (by positivity)
      _ = (2 : ℝ) ^ p := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hpow_cmp : n * p + n ≤ n * (n + 1) / 2 := by
    have h2p : 2 * p + 1 ≤ n := by omega
    have hmul : 2 * (n * p + n) ≤ n * (n + 1) := by
      have : n * (2 * p + 2) ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
      linarith
    omega
  have hcomb : (R + (n : ℝ)) ^ n * ((2 : ℝ) ^ R) ^ n ≤
      (2 : ℝ) ^ (n * (n + 1) / 2) * (1 / 2 : ℝ) ^ n := by
    have h1 : ((R + (n : ℝ)) * (2 : ℝ) ^ R) ^ n ≤ ((2 : ℝ) ^ p) ^ n :=
      pow_le_pow_left₀ (by positivity) hstep_base n
    rw [mul_pow, ← pow_mul, mul_comm p n] at h1
    have h2 : (2 : ℝ) ^ (n * p) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n * (n + 1) / 2) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpow_cmp
    have h3 : (2 : ℝ) ^ (n * p) ≤ (2 : ℝ) ^ (n * (n + 1) / 2) * (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h2
    exact le_trans h1 h3
  have hpow_cancel : (2 : ℝ) ^ (n * (n - 1) / 2) * ((2 : ℝ) ^ (n * n))⁻¹ =
      ((2 : ℝ) ^ (n * (n + 1) / 2))⁻¹ := by
    have h2ne : ((2 : ℝ) ^ (n * n)) ≠ 0 := by positivity
    have h3ne : ((2 : ℝ) ^ (n * (n + 1) / 2)) ≠ 0 := by positivity
    rw [← div_eq_mul_inv, div_eq_iff h2ne, inv_mul_eq_div, eq_div_iff h3ne, ← pow_add, tri_add_compl]
  calc ‖D n b z‖
      ≤ (2 : ℝ) ^ (n * (n - 1) / 2) *
        (∏ j ∈ Finset.range n, ‖z - (j : ℂ)‖) *
        (b + (2 ^ n : ℝ)) ^ R *
        b ^ (-(n : ℝ)) := hmain
    _ ≤ (2 : ℝ) ^ (n * (n - 1) / 2) *
        (R + (n : ℝ)) ^ n *
        ((2 : ℝ) ^ (2 * R) * ((2 : ℝ) ^ R) ^ n) *
        ((2 : ℝ) ^ (n * n))⁻¹ := by
        refine mul_le_mul ?_ hbneg (Real.rpow_nonneg (by linarith) _) (by positivity)
        refine mul_le_mul ?_ hbrpow (Real.rpow_nonneg (by positivity) _) (by positivity)
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ((2 : ℝ) ^ (n * (n - 1) / 2) * ((2 : ℝ) ^ (n * n))⁻¹) *
        (2 : ℝ) ^ (2 * R) *
        ((R + (n : ℝ)) ^ n * ((2 : ℝ) ^ R) ^ n) := by ring
    _ = ((2 : ℝ) ^ (n * (n + 1) / 2))⁻¹ * (2 : ℝ) ^ (2 * R) *
        ((R + (n : ℝ)) ^ n * ((2 : ℝ) ^ R) ^ n) := by rw [hpow_cancel]
    _ ≤ ((2 : ℝ) ^ (n * (n + 1) / 2))⁻¹ * (2 : ℝ) ^ (2 * R) *
        ((2 : ℝ) ^ (n * (n + 1) / 2) * (1 / 2 : ℝ) ^ n) := by
        exact mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (2 : ℝ) ^ (2 * R) * (1 / 2 : ℝ) ^ n := by
        have hne : ((2 : ℝ) ^ (n * (n + 1) / 2)) ≠ 0 := by positivity
        field_simp [hne]

private lemma norm_D_triv {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {b : ℝ}
    (hb_lo : 1 ≤ b) (hb_hi : b ≤ (2 ^ n : ℝ) + 1) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D n b z‖ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 2)) ^ R := by
  unfold D
  calc ‖∑ k ∈ Finset.range (2 ^ n), (t k : ℂ) * ((b + (k : ℝ) : ℝ) : ℂ) ^ z‖
      ≤ ∑ k ∈ Finset.range (2 ^ n), ‖(t k : ℂ) * ((b + (k : ℝ) : ℝ) : ℂ) ^ z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (2 ^ n), ((2 : ℝ) ^ (n + 2)) ^ R := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hklt : (k : ℝ) ≤ (2 ^ n : ℝ) := by
          exact_mod_cast le_of_lt (Finset.mem_range.mp hk)
        have hpos : 0 < b + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h1 : 1 ≤ b + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hle : b + (k : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          have h4 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by ring
          linarith
        rw [norm_mul, norm_t_eq_one, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        calc (b + (k : ℝ)) ^ z.re
            ≤ (b + (k : ℝ)) ^ R := Real.rpow_le_rpow_of_exponent_le h1 (le_trans (Complex.re_le_norm z) hz)
          _ ≤ ((2 : ℝ) ^ (n + 2)) ^ R := Real.rpow_le_rpow hpos.le hle hR
    _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 2)) ^ R := by simp

private noncomputable def blockL (n : ℕ) (z : ℂ) : ℂ := -D n (2 ^ n : ℝ) z
private noncomputable def blockF (n : ℕ) (z : ℂ) : ℂ := -D n ((2 ^ n : ℝ) + 1) z

private noncomputable def funcL (z : ℂ) : ℂ := ∑' n : ℕ, blockL n z
private noncomputable def funcF (z : ℂ) : ℂ := 1 + ∑' n : ℕ, blockF n z

private lemma sum_blockL (N : ℕ) (z : ℂ) :
    ∑ n ∈ Finset.range N, blockL n z = partialL N z := by
  induction N with
  | zero => simp [partialL]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold partialL blockL D
    have hle1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have hle2 : 2 ^ N ≤ 2 ^ (N + 1) := by rw [pow_succ]; omega
    rw [← Finset.sum_Ico_consecutive _ hle1 hle2]
    congr 1
    have hbij : ∑ k ∈ Finset.Ico (2 ^ N) (2 ^ (N + 1)), (t k : ℂ) * (k : ℂ) ^ z =
        ∑ k ∈ Finset.range (2 ^ N), (t (2 ^ N + k) : ℂ) * ((2 ^ N + k : ℕ) : ℂ) ^ z := by
      refine Finset.sum_nbij' (fun k => k - 2 ^ N) (fun j => 2 ^ N + j) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
        rw [pow_succ] at hk
        omega
      · intro j hj
        simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
        rw [pow_succ]
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        omega
      · intro j _
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have hsub : 2 ^ N + (k - 2 ^ N) = k := by omega
        rw [hsub]
    rw [hbij, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [t_shift N k (Finset.mem_range.mp hk)]
    push_cast
    ring

private lemma sum_blockF (N : ℕ) (z : ℂ) :
    1 + ∑ n ∈ Finset.range N, blockF n z = partialF N z := by
  induction N with
  | zero => simp [partialF, t]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    unfold partialF blockF D
    rw [pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [t_shift N k (Finset.mem_range.mp hk)]
    push_cast
    rw [show (2 : ℂ) ^ N + 1 + (k : ℂ) = (2 : ℂ) ^ N + (k : ℂ) + 1 by ring]
    ring

private lemma differentiable_D (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Differentiable ℂ (fun z : ℂ => D n b z) := by
  unfold D
  refine Differentiable.fun_sum (fun k _ => ?_)
  have hne : (((b + (k : ℝ) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < b + (k : ℝ)).ne'
  exact (differentiable_id.const_cpow (Or.inl hne)).const_mul (t k : ℂ)

private noncomputable def majorant (R : ℝ) (n : ℕ) : ℝ :=
  if n < 4 * (Nat.ceil R + 1) + 10 then (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 2)) ^ R
  else (2 : ℝ) ^ (2 * R) * (1 / 2 : ℝ) ^ n

private lemma summable_majorant (R : ℝ) : Summable (majorant R) := by
  have hgeom : Summable (fun n : ℕ => (2 : ℝ) ^ (2 * R) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine hgeom.congr_cofinite ?_
  rw [Nat.cofinite_eq_atTop]
  refine Filter.eventually_atTop.mpr ⟨4 * (Nat.ceil R + 1) + 10, fun n hn => ?_⟩
  dsimp [majorant]
  rw [if_neg (not_lt.mpr hn)]

private lemma norm_blockL_le_majorant {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖blockL n z‖ ≤ majorant R n := by
  dsimp [blockL, majorant]
  rw [norm_neg]
  split_ifs with hlt
  · exact norm_D_triv hR n (one_le_pow₀ (by norm_num)) (by linarith) hz
  · exact norm_D_le_geom hR (not_lt.mp hlt) le_rfl (by linarith) hz

private lemma norm_blockF_le_majorant {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖blockF n z‖ ≤ majorant R n := by
  dsimp [blockF, majorant]
  rw [norm_neg]
  split_ifs with hlt
  · have h1 : (1 : ℝ) ≤ (2 ^ n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (2 ^ n : ℝ) := by positivity
      linarith
    exact norm_D_triv hR n h1 le_rfl hz
  · exact norm_D_le_geom hR (not_lt.mp hlt) (by linarith) le_rfl hz

private lemma tendsto_partialL (z : ℂ) : Tendsto (fun n : ℕ => partialL n z) atTop (nhds (funcL z)) := by
  have hsum : Summable (fun n : ℕ => blockL n z) :=
    Summable.of_norm_bounded (summable_majorant ‖z‖)
      (fun n => norm_blockL_le_majorant (norm_nonneg z) n le_rfl)
  have htsum := hsum.hasSum.tendsto_sum_nat
  simpa [funcL, sum_blockL] using htsum

private lemma tendsto_partialF (z : ℂ) : Tendsto (fun n : ℕ => partialF n z) atTop (nhds (funcF z)) := by
  have hsum : Summable (fun n : ℕ => blockF n z) :=
    Summable.of_norm_bounded (summable_majorant ‖z‖)
      (fun n => norm_blockF_le_majorant (norm_nonneg z) n le_rfl)
  have htsum := (hsum.hasSum.tendsto_sum_nat).const_add (1 : ℂ)
  simpa [funcF, sum_blockF] using htsum

private lemma differentiable_funcL : Differentiable ℂ funcL := by
  intro z
  set R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by positivity
  have hdiffOn : DifferentiableOn ℂ funcL (Metric.ball (0 : ℂ) R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_majorant R) ?_
      Metric.isOpen_ball ?_
    · intro n
      exact (differentiable_D n (by positivity)).neg.differentiableOn
    · intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact norm_blockL_le_majorant hR n hw.le
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

private lemma differentiable_funcF : Differentiable ℂ funcF := by
  intro z
  set R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by positivity
  have hdiffOn : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, blockF n w) (Metric.ball (0 : ℂ) R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_majorant R) ?_
      Metric.isOpen_ball ?_
    · intro n
      exact (differentiable_D n (by positivity)).neg.differentiableOn
    · intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact norm_blockF_le_majorant hR n hw.le
  have h1 : DifferentiableAt ℂ (fun w : ℂ => ∑' n : ℕ, blockF n w) z :=
    hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))
  exact (differentiableAt_const (1 : ℂ)).add h1

private lemma funcL_nat_pos (m : ℕ) (hm : 0 < m) : funcL (m : ℂ) = 0 :=
  tendsto_nhds_unique (tendsto_partialL (m : ℂ)) (conjunct1 m hm)

private lemma funcL_zero : funcL 0 = -1 := by
  have hconst : Tendsto (fun n : ℕ => partialL n 0) atTop (nhds (-1 : ℂ)) := by
    apply tendsto_atTop_of_eventually_const (i₀ := 1)
    intro n hn
    unfold partialL
    have hpos : 0 < 2 ^ n := by positivity
    have hsum0 := prouhet n 0 (by omega)
    have h1 : ∑ k ∈ Finset.Ico 1 (2 ^ n), (t k : ℂ) * (k : ℂ) ^ (0 : ℂ) =
        ((∑ k ∈ Finset.range (2 ^ n), t k * (k : ℤ) ^ 0 : ℤ) : ℂ) - (t 0 : ℂ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpos]
      push_cast
      simp
    rw [h1, hsum0]
    simp [t]
  exact tendsto_nhds_unique (tendsto_partialL 0) hconst

private lemma partialL_add_partialF_succ (n : ℕ) (z : ℂ) :
    partialL (n + 1) z + partialF (n + 1) z = (2 : ℂ) ^ z * (partialL n z - partialF n z) := by
  have hpow2 : ∀ m : ℕ, ((2 * m : ℕ) : ℂ) ^ z = (2 : ℂ) ^ z * (m : ℂ) ^ z := by
    intro m
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have h := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg m) z
    simpa using h
  have hsplit_range : ∀ (m : ℕ) (g : ℕ → ℂ),
      ∑ k ∈ Finset.range (2 * m), g k =
        (∑ j ∈ Finset.range m, g (2 * j)) +
        (∑ j ∈ Finset.range m, g (2 * j + 1)) := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hL : partialL (n + 1) z =
      (2 : ℂ) ^ z * partialL n z -
        ∑ j ∈ Finset.range (2 ^ n), (t j : ℂ) * ((2 * j + 1 : ℕ) : ℂ) ^ z := by
    unfold partialL
    have hpos1 : 0 < 2 ^ (n + 1) := by positivity
    have hpos0 : 0 < 2 ^ n := by positivity
    have hadd0 : ∀ N : ℕ, 0 < 2 ^ N →
        ∑ k ∈ Finset.Ico 1 (2 ^ N), (t k : ℂ) * (k : ℂ) ^ z =
          (∑ k ∈ Finset.range (2 ^ N), if k = 0 then (0 : ℂ) else (t k : ℂ) * (k : ℂ) ^ z) := by
      intro N hN
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [if_neg (by have := (Finset.mem_Ico.mp hk).1; omega)]
    rw [hadd0 (n + 1) hpos1, pow_succ', hsplit_range, hadd0 n hpos0]
    have heven : ∑ j ∈ Finset.range (2 ^ n),
        (if 2 * j = 0 then (0 : ℂ) else (t (2 * j) : ℂ) * ((2 * j : ℕ) : ℂ) ^ z) =
        (2 : ℂ) ^ z * ∑ j ∈ Finset.range (2 ^ n),
          (if j = 0 then (0 : ℂ) else (t j : ℂ) * (j : ℂ) ^ z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = 0
      · subst hj; simp
      · have h2j : 2 * j ≠ 0 := by omega
        rw [if_neg h2j, if_neg hj, t_two_mul, hpow2]
        ring
    have hodd : ∑ j ∈ Finset.range (2 ^ n),
        (if 2 * j + 1 = 0 then (0 : ℂ) else (t (2 * j + 1) : ℂ) * ((2 * j + 1 : ℕ) : ℂ) ^ z) =
        -∑ j ∈ Finset.range (2 ^ n), (t j : ℂ) * ((2 * j + 1 : ℕ) : ℂ) ^ z := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [if_neg (by omega), t_two_mul_add_one]
      push_cast
      ring
    rw [heven, hodd, sub_eq_add_neg]
  have hF : partialF (n + 1) z =
      (∑ j ∈ Finset.range (2 ^ n), (t j : ℂ) * ((2 * j + 1 : ℕ) : ℂ) ^ z) -
        (2 : ℂ) ^ z * partialF n z := by
    unfold partialF
    rw [pow_succ', hsplit_range]
    have heven : ∑ j ∈ Finset.range (2 ^ n), (t (2 * j) : ℂ) * ((2 * j + 1 : ℕ) : ℂ) ^ z =
        ∑ j ∈ Finset.range (2 ^ n), (t j : ℂ) * ((2 * j + 1 : ℕ) : ℂ) ^ z := by
      refine Finset.sum_congr rfl (fun j _ => by rw [t_two_mul])
    have hodd : ∑ j ∈ Finset.range (2 ^ n), (t (2 * j + 1) : ℂ) * ((2 * j + 1 + 1 : ℕ) : ℂ) ^ z =
        -(2 : ℂ) ^ z * ∑ j ∈ Finset.range (2 ^ n), (t j : ℂ) * ((j + 1 : ℕ) : ℂ) ^ z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [t_two_mul_add_one, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, hpow2]
      push_cast
      ring
    rw [heven, hodd, sub_eq_add_neg]
    ring
  rw [hL, hF]
  ring

private lemma functional_identity (z : ℂ) :
    (1 - (2 : ℂ) ^ z) * funcL z = -(1 + (2 : ℂ) ^ z) * funcF z := by
  have hlhs : Tendsto (fun n : ℕ => partialL (n + 1) z + partialF (n + 1) z)
      atTop (nhds (funcL z + funcF z)) :=
    ((tendsto_partialL z).comp (tendsto_add_atTop_nat 1)).add
      ((tendsto_partialF z).comp (tendsto_add_atTop_nat 1))
  have hrhs : Tendsto (fun n : ℕ => (2 : ℂ) ^ z * (partialL n z - partialF n z))
      atTop (nhds ((2 : ℂ) ^ z * (funcL z - funcF z))) :=
    ((tendsto_partialL z).sub (tendsto_partialF z)).const_mul ((2 : ℂ) ^ z)
  have heq_seq : (fun n : ℕ => partialL (n + 1) z + partialF (n + 1) z) =
      (fun n : ℕ => (2 : ℂ) ^ z * (partialL n z - partialF n z)) := by
    ext n
    exact partialL_add_partialF_succ n z
  rw [heq_seq] at hlhs
  have hlim := tendsto_nhds_unique hlhs hrhs
  linear_combination hlim

private lemma imaginary_zeros (m : ℤ) :
    funcL (((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I / (Real.log 2 : ℂ)) = 0 := by
  set z : ℂ := ((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I / (Real.log 2 : ℂ)
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h2z : (2 : ℂ) ^ z = -1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hlog2]
    have hmul : (Real.log 2 : ℂ) * z = ((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I := by
      dsimp [z]
      field_simp [hlog2_ne]
    rw [hmul]
    push_cast
    rw [show (2 * (m : ℂ) + 1) * (Real.pi : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
    rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hfi := functional_identity z
  rw [h2z] at hfi
  have h2 : (2 : ℂ) * funcL z = 0 := by linear_combination hfi
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma not_only_if :
    ¬ (∀ z : ℂ, funcL z = 0 → ∃ m : ℕ, 0 < m ∧ z = (m : ℂ)) := by
  intro hall
  have hz0 := imaginary_zeros 0
  obtain ⟨m, _, hm⟩ := hall _ hz0
  have him := congrArg Complex.im hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hleft : ((((2 * (0 : ℤ) + 1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I / (Real.log 2 : ℂ))).im =
      Real.pi / Real.log 2 := by
    have h : (((2 * (0 : ℤ) + 1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I / (Real.log 2 : ℂ)) =
        ((Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hleft, Complex.natCast_im] at him
  have hpos : 0 < Real.pi / Real.log 2 := div_pos Real.pi_pos hlog2_pos
  linarith

private lemma thue_morse_prod_eq_sum (n : ℕ) (u : ℝ) :
    ∏ k ∈ Finset.range n, (1 - Real.exp (-(2 ^ k : ℝ) * u)) =
      ∑ j ∈ Finset.range (2 ^ n), (t j : ℝ) * Real.exp (-(j : ℝ) * u) := by
  induction n with
  | zero => simp [t]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, pow_succ, mul_two, Finset.sum_range_add]
    rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [t_shift n j (Finset.mem_range.mp hj)]
    push_cast
    have hexp : Real.exp (-(j : ℝ) * u) * Real.exp (-(2 ^ n : ℝ) * u) =
        Real.exp (-((2 ^ n : ℝ) + (j : ℝ)) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc -((t j : ℝ) * Real.exp (-(j : ℝ) * u) * Real.exp (-(2 ^ n : ℝ) * u))
        = -((t j : ℝ) * (Real.exp (-(j : ℝ) * u) * Real.exp (-(2 ^ n : ℝ) * u))) := by ring
      _ = -(t j : ℝ) * Real.exp (-((2 ^ n : ℝ) + (j : ℝ)) * u) := by rw [hexp]; ring

private lemma multipliable_thue_morse_exp {u : ℝ} (hu : 0 < u) :
    Multipliable (fun k : ℕ => 1 - Real.exp (-(2 ^ k : ℝ) * u)) := by
  have hsumm : Summable (fun k : ℕ => -Real.exp (-(2 ^ k : ℝ) * u)) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (Real.exp_pos (-u)).le (Real.exp_lt_one_iff.mpr (by linarith))) ?_
    intro k
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hk2 : (k : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
    nlinarith
  simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hsumm

private lemma integral_exp_mul_cpow {j : ℕ} {z : ℂ} (hz : z.re < 0) :
    ∫ u in Set.Ioi (0 : ℝ),
        ((Real.exp (-((j + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) =
      ((j + 1 : ℕ) : ℂ) ^ z * Complex.Gamma (-z) := by
  set a : ℝ := ((j + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hre : 0 < (-z).re := by simp [hz]
  rw [Complex.Gamma_eq_integral hre, Complex.GammaIntegral]
  have hscale := integral_comp_mul_left_Ioi
    (fun v : ℝ => ((Real.exp (-v) : ℝ) : ℂ) * (v : ℂ) ^ (-z - 1)) 0 ha
  rw [mul_zero] at hscale
  have hrewrite : ∫ u in Set.Ioi (0 : ℝ),
      ((Real.exp (-(a * u)) : ℝ) : ℂ) * (a * u : ℝ) ^ (-z - 1) =
      ((a : ℂ) ^ (-z - 1)) *
        ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-a * u) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu_pos : 0 < u := hu
    have hmul : ((a * u : ℝ) : ℂ) ^ (-z - 1) = (a : ℂ) ^ (-z - 1) * (u : ℂ) ^ (-z - 1) := by
      rw [Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg ha.le hu_pos.le (-z - 1)
    rw [hmul, show -(a * u) = -a * u by ring]
    ring
  rw [hrewrite] at hscale
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpow_ne : (a : ℂ) ^ (-z - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hane]
    exact Complex.exp_ne_zero _
  have hpow_inv : ((a : ℂ) ^ (-z - 1))⁻¹ * (a⁻¹ : ℝ) = (a : ℂ) ^ z := by
    rw [← Complex.cpow_neg, Complex.ofReal_inv, ← Complex.cpow_neg_one (a : ℂ),
      ← Complex.cpow_add _ _ hane]
    congr 1
    ring
  have hsolve : ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-a * u) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) =
      ((a : ℂ) ^ (-z - 1))⁻¹ * (((a⁻¹ : ℝ) : ℂ) *
        ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) := by
    calc ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-a * u) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)
        = ((a : ℂ) ^ (-z - 1))⁻¹ * ((a : ℂ) ^ (-z - 1) *
            ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-a * u) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)) := by
          rw [inv_mul_cancel_left₀ hpow_ne]
      _ = ((a : ℂ) ^ (-z - 1))⁻¹ * (((a⁻¹ : ℝ) : ℂ) *
            ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) := by
          rw [hscale, Complex.real_smul]
  rw [hsolve, ← mul_assoc, hpow_inv]
  simp [a]

private lemma integrable_exp_mul_cpow {j : ℕ} {z : ℂ} (hz : z.re < 0) :
    IntegrableOn (fun u : ℝ =>
      ((Real.exp (-((j + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)) (Set.Ioi 0) := by
  have hre : 0 < (-z).re := by simp [hz]
  have hdom := Real.GammaIntegral_convergent hre
  refine Integrable.mono' hdom ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).rexp)).continuousOn.mul ?_
    refine continuousOn_of_forall_continuousAt (fun u hu => ?_)
    exact ((Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hu)).hasDerivAt.continuousAt).comp
      Complex.continuous_ofReal.continuousAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    have hu_pos : 0 < u := hu
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hexp_le : Real.exp (-((j + 1 : ℕ) : ℝ) * u) ≤ Real.exp (-u) := by
      refine Real.exp_le_exp.mpr ?_
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith
    have hre_eq : (-z - 1).re = (-z).re - 1 := by simp
    rw [hre_eq]
    exact mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hu_pos.le _)

private lemma integral_representation {z : ℂ} (hz : z.re < 0) :
    (1 - (2 : ℂ) ^ z) * Complex.Gamma (-z) * funcL z =
      -(1 + (2 : ℂ) ^ z) *
        ∫ u in Set.Ioi (0 : ℝ),
          ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) *
            ((∏' k : ℕ, (1 - Real.exp (-(2 ^ k : ℝ) * u)) : ℝ) : ℂ) := by
  have hre : 0 < (-z).re := by simp [hz]
  let g : ℕ → ℝ → ℂ := fun n u =>
    ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) *
      ((∏ k ∈ Finset.range n, (1 - Real.exp (-(2 ^ k : ℝ) * u)) : ℝ) : ℂ)
  let glim : ℝ → ℂ := fun u =>
    ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) *
      ((∏' k : ℕ, (1 - Real.exp (-(2 ^ k : ℝ) * u)) : ℝ) : ℂ)
  have hg_eval : ∀ n : ℕ, ∫ u in Set.Ioi (0 : ℝ), g n u = Complex.Gamma (-z) * partialF n z := by
    intro n
    have hfun : ∀ u ∈ Set.Ioi (0 : ℝ), g n u =
        ∑ j ∈ Finset.range (2 ^ n), (t j : ℂ) *
          (((Real.exp (-((j + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)) := by
      intro u _
      dsimp [g]
      rw [thue_morse_prod_eq_sum]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hexp : Complex.exp (-(u : ℂ)) * Complex.exp (-(j : ℂ) * (u : ℂ)) =
          Complex.exp (-((j : ℂ) + 1) * (u : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      calc Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (-z - 1) *
              ((t j : ℂ) * Complex.exp (-(j : ℂ) * (u : ℂ)))
          = (t j : ℂ) * ((Complex.exp (-(u : ℂ)) * Complex.exp (-(j : ℂ) * (u : ℂ))) *
              (u : ℂ) ^ (-z - 1)) := by ring
        _ = (t j : ℂ) * (Complex.exp (-((j : ℂ) + 1) * (u : ℂ)) * (u : ℂ) ^ (-z - 1)) := by
            rw [hexp]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun,
      MeasureTheory.integral_finsetSum _ (fun j _ => (integrable_exp_mul_cpow hz).const_mul (t j : ℂ))]
    unfold partialF
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_cpow hz]
    ring
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((Complex.continuous_ofReal.comp continuous_neg.rexp).continuousOn.mul ?_).mul ?_
    · refine continuousOn_of_forall_continuousAt (fun u hu => ?_)
      exact ((Complex.hasStrictDerivAt_cpow_const
        (Complex.ofReal_mem_slitPlane.mpr hu)).hasDerivAt.continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    · refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
      refine Continuous.continuousOn ?_
      exact continuous_finsetProd _ (fun k _ =>
        continuous_const.sub ((continuous_const.mul continuous_id).rexp))
  have hbound : ∀ n : ℕ, ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖g n u‖ ≤ Real.exp (-u) * u ^ ((-z).re - 1) := by
    intro n
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    have hu_pos : 0 < u := hu
    dsimp [g]
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range n, (1 - Real.exp (-(2 ^ k : ℝ) * u)) := by
      refine Finset.prod_nonneg (fun k _ => ?_)
      have : Real.exp (-(2 ^ k : ℝ) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])
      linarith
    have hprod_le1 : ∏ k ∈ Finset.range n, (1 - Real.exp (-(2 ^ k : ℝ) * u)) ≤ 1 := by
      refine Finset.prod_le_one (fun k _ => ?_) (fun k _ => ?_)
      · have : Real.exp (-(2 ^ k : ℝ) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])
        linarith
      · linarith [Real.exp_pos (-(2 ^ k : ℝ) * u)]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.norm_of_nonneg hprod_nonneg]
    have hre_eq : (-z - 1).re = (-z).re - 1 := by simp
    rw [hre_eq]
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _)) hprod_le1
  have hlim : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun n : ℕ => g n u) atTop (nhds (glim u)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    have hprod := (multipliable_thue_morse_exp hu).hasProd_iff_tendsto_nat.mp
      (multipliable_thue_morse_exp hu).hasProd
    exact (Complex.continuous_ofReal.tendsto _ |>.comp hprod).const_mul _
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun u : ℝ => Real.exp (-u) * u ^ ((-z).re - 1)) hmeas
    (Real.GammaIntegral_convergent hre) hbound hlim
  have hrhs_tend : Tendsto (fun n : ℕ => Complex.Gamma (-z) * partialF n z)
      atTop (nhds (Complex.Gamma (-z) * funcF z)) :=
    (tendsto_partialF z).const_mul (Complex.Gamma (-z))
  simp_rw [hg_eval] at hdct
  have hint_eq : Complex.Gamma (-z) * funcF z = ∫ u in Set.Ioi (0 : ℝ), glim u :=
    tendsto_nhds_unique hrhs_tend hdct
  have hfi := functional_identity z
  calc (1 - (2 : ℂ) ^ z) * Complex.Gamma (-z) * funcL z
      = Complex.Gamma (-z) * ((1 - (2 : ℂ) ^ z) * funcL z) := by ring
    _ = Complex.Gamma (-z) * (-(1 + (2 : ℂ) ^ z) * funcF z) := by rw [hfi]
    _ = -(1 + (2 : ℂ) ^ z) * (Complex.Gamma (-z) * funcF z) := by ring
    _ = -(1 + (2 : ℂ) ^ z) * ∫ u in Set.Ioi (0 : ℝ), glim u := by rw [hint_eq]

end OMA.S_mse_2722327_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mse_2722327_c2.main := by
  refine ⟨OMA.S_mse_2722327_c2_Proof.conjunct1, ?_⟩
  refine ⟨OMA.S_mse_2722327_c2_Proof.funcL, OMA.S_mse_2722327_c2_Proof.funcF,
    OMA.S_mse_2722327_c2_Proof.tendsto_partialL,
    OMA.S_mse_2722327_c2_Proof.tendsto_partialF,
    OMA.S_mse_2722327_c2_Proof.differentiable_funcL,
    OMA.S_mse_2722327_c2_Proof.differentiable_funcF,
    OMA.S_mse_2722327_c2_Proof.funcL_nat_pos,
    OMA.S_mse_2722327_c2_Proof.funcL_zero,
    OMA.S_mse_2722327_c2_Proof.imaginary_zeros,
    OMA.S_mse_2722327_c2_Proof.not_only_if,
    OMA.S_mse_2722327_c2_Proof.functional_identity,
    fun _ hz => OMA.S_mse_2722327_c2_Proof.integral_representation hz⟩
