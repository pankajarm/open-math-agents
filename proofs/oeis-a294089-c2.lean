import OMAStatements.S_oeis_a294089_c2
import Mathlib

/-!
Proof of oeis-a294089-c2: statement 1, the rationality of s(n) * sqrt(5) / Pi^(2n) for every n >= 1, by the
classical Gauss sum identity for (k/5) and the cosine series of Bernoulli polynomials from Mathlib (theorem
`rational`). The helper lemma `a_six` at the end is not claimed and is not used by the solution: it keeps
on record that statement 2 fails at n = 6, and it is the merged disproof of the earlier edition oeis-a294089,
by @yhay81 (pull request 51007 of lefttosolve2/open-math-agents; an earlier disproof is @jleguina's, pull
request 13331), reproduced with credit and with the namespace changed.
-/

namespace OMA.P_oeis_a294089_c2

open OMA.S_oeis_a294089_c2 Real

lemma cos_two_fifths : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h, cos_two_mul, cos_pi_div_five]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

lemma cos_four_fifths : cos (4 * π / 5) = -((1 + √5) / 4) := by
  have h : 4 * π / 5 = π - π / 5 := by ring
  rw [h, cos_pi_sub, cos_pi_div_five]

lemma cos_shift (y : ℝ) (q : ℕ) : cos (y + q * (2 * π)) = cos y := cos_add_nat_mul_two_pi y q

lemma l2 : legendreSym 5 2 = -1 := by
  rw [legendreSym.eq_neg_one_iff]; decide

lemma l3 : legendreSym 5 3 = -1 := by
  rw [legendreSym.eq_neg_one_iff]; decide

lemma l4 : legendreSym 5 4 = 1 := by
  rw [legendreSym.eq_one_iff (p := 5) (by decide)]; decide

lemma leg (r : ℕ) (hr : r < 5) : chi r = if r = 0 then 0 else if r = 1 ∨ r = 4 then 1 else -1 := by
  unfold chi
  interval_cases r <;> simp [l2, l3, l4]

lemma chi_mod (m : ℕ) : chi m = chi (m % 5) := by
  unfold chi
  rw [legendreSym.mod 5 (m : ℤ)]
  norm_cast

lemma gauss (m : ℕ) :
    chi m * √5 = 2 * cos (2 * π * m * (1 / 5)) - 2 * cos (2 * π * m * (2 / 5)) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ m = 5 * q + r := ⟨m / 5, m % 5, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod m 5).symm⟩
  have hm : (5 * q + r) % 5 = r := by omega
  rw [chi_mod, hm, leg r hr]
  have e1 : 2 * π * ((5 * q + r : ℕ) : ℝ) * (1 / 5) = 2 * π * r / 5 + (q : ℕ) * (2 * π) := by
    push_cast; ring
  have e2 : 2 * π * ((5 * q + r : ℕ) : ℝ) * (2 / 5) = 4 * π * r / 5 + (2 * q : ℕ) * (2 * π) := by
    push_cast; ring
  rw [e1, e2, cos_shift, cos_shift]
  have A := cos_two_fifths
  have B := cos_four_fifths
  interval_cases r
  · simp
  · simp only [Nat.cast_one, mul_one]; rw [A, B]; simp; ring
  · have c1 : cos (2 * π * ((2 : ℕ) : ℝ) / 5) = cos (4 * π / 5) := by congr 1; push_cast; ring
    have c2 : cos (4 * π * ((2 : ℕ) : ℝ) / 5) = cos (2 * π / 5) := by
      rw [show 4 * π * ((2 : ℕ) : ℝ) / 5 = ((1 : ℕ) : ℝ) * (2 * π) - 2 * π / 5 by push_cast; ring,
        cos_nat_mul_two_pi_sub]
    rw [c1, c2, A, B]; simp; ring
  · have c1 : cos (2 * π * ((3 : ℕ) : ℝ) / 5) = cos (4 * π / 5) := by
      rw [show 2 * π * ((3 : ℕ) : ℝ) / 5 = ((1 : ℕ) : ℝ) * (2 * π) - 4 * π / 5 by push_cast; ring,
        cos_nat_mul_two_pi_sub]
    have c2 : cos (4 * π * ((3 : ℕ) : ℝ) / 5) = cos (2 * π / 5) := by
      rw [show 4 * π * ((3 : ℕ) : ℝ) / 5 = 2 * π / 5 + ((1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
        cos_shift]
    rw [c1, c2, A, B]; simp; ring
  · have c1 : cos (2 * π * ((4 : ℕ) : ℝ) / 5) = cos (2 * π / 5) := by
      rw [show 2 * π * ((4 : ℕ) : ℝ) / 5 = ((1 : ℕ) : ℝ) * (2 * π) - 2 * π / 5 by push_cast; ring,
        cos_nat_mul_two_pi_sub]
    have c2 : cos (4 * π * ((4 : ℕ) : ℝ) / 5) = cos (4 * π / 5) := by
      rw [show 4 * π * ((4 : ℕ) : ℝ) / 5 = ((2 : ℕ) : ℝ) * (2 * π) - 4 * π / 5 by push_cast; ring,
        cos_nat_mul_two_pi_sub]
    rw [c1, c2, A, B]; simp; ring

lemma bern_eval (m : ℕ) (x : ℚ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli m)).eval (x : ℝ) =
      (((Polynomial.bernoulli m).eval x : ℚ) : ℝ) := by
  rw [Polynomial.eval_map, show (x : ℝ) = algebraMap ℚ ℝ x from rfl, Polynomial.eval₂_at_apply]
  rfl

theorem rational (n : ℕ) (hn : 0 < n) :
    ∃ q : ℚ, s n * Real.sqrt 5 / Real.pi ^ (2 * n) = q := by
  have hk : n ≠ 0 := by omega
  have h1 := hasSum_one_div_nat_pow_mul_cos hk (x := 1 / 5) ⟨by norm_num, by norm_num⟩
  have h2 := hasSum_one_div_nat_pow_mul_cos hk (x := 2 / 5) ⟨by norm_num, by norm_num⟩
  set C : ℝ := (-1 : ℝ) ^ (n + 1) * (2 * π) ^ (2 * n) / 2 / Nat.factorial (2 * n) with hC
  have hsum : HasSum (fun k : ℕ => chi k * √5 / (k : ℝ) ^ (2 * n))
      (2 * (C * (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval (1 / 5)) -
        2 * (C * (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval (2 / 5))) := by
    have hfun : (fun k : ℕ => chi k * √5 / (k : ℝ) ^ (2 * n)) = fun k : ℕ =>
        2 * (1 / (k : ℝ) ^ (2 * n) * cos (2 * π * k * (1 / 5))) -
          2 * (1 / (k : ℝ) ^ (2 * n) * cos (2 * π * k * (2 / 5))) := by
      funext k
      rw [div_eq_mul_one_div (chi k * √5), gauss k]
      ring
    rw [hfun]
    exact (h1.mul_left 2).sub (h2.mul_left 2)
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_pow (by omega : 2 * n ≠ 0),
    div_zero, sub_zero] at hshift
  have hs : s n * √5 = 2 * (C * (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval (1 / 5)) -
        2 * (C * (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval (2 / 5)) := by
    rw [← hshift.tsum_eq, s, ← tsum_mul_right]
    congr 1
    funext k
    push_cast
    ring
  refine ⟨(-1) ^ (n + 1) * 2 ^ (2 * n) / Nat.factorial (2 * n) *
    ((Polynomial.bernoulli (2 * n)).eval (1 / 5) - (Polynomial.bernoulli (2 * n)).eval (2 / 5)), ?_⟩
  have e15 : ((1 / 5 : ℚ) : ℝ) = 1 / 5 := by norm_num
  have e25 : ((2 / 5 : ℚ) : ℝ) = 2 / 5 := by norm_num
  rw [hs, ← e15, ← e25, bern_eval, bern_eval, hC]
  have hpi : (π : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hf : (Nat.factorial (2 * n) : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hpi, mul_pow]
  push_cast
  field_simp

/- Not claimed. Helper lemma kept for the record: a(6) = 0, so statement 2 of the site text fails at n = 6.
This is @yhay81's disproof of oeis-a294089 (pull request 51007; an earlier disproof is @jleguina's, pull
request 13331), reproduced with credit. It is not part of the claim of this edition. -/
lemma a_six : a 6 = 0 := by
  rw [a, dif_neg]
  rintro ⟨m, hm⟩
  let g : ℕ → ℝ := fun k => 1 / ((k + 1 : ℕ) : ℝ) ^ 12
  let f : ℕ → ℝ := fun k => chi (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 12
  have hg0 : ∀ k, 0 ≤ g k := fun _ => by positivity
  have hbd (n : ℕ) : ∑ k ∈ Finset.range n, g (k + 6) ≤ 1 / 6 / 7 ^ 10 := by
    calc ∑ k ∈ Finset.range n, g (k + 6)
        ≤ ∑ k ∈ Finset.range n, (1 / (k + 6 : ℝ) - 1 / ((k + 1 : ℕ) + 6 : ℝ)) / 7 ^ 10 :=
          Finset.sum_le_sum fun k _ => by
            rw [show g (k + 6) = 1 / (k + 7 : ℝ) ^ 12 by dsimp [g]; push_cast; ring,
              show (1 / (k + 6 : ℝ) - 1 / ((k + 1 : ℕ) + 6 : ℝ)) / 7 ^ 10 =
                1 / (7 ^ 10 * ((k + 6) * (k + 7))) by push_cast; field_simp; ring]
            apply one_div_le_one_div_of_le (by positivity)
            have : (7 : ℝ) ^ 10 ≤ (k + 7 : ℝ) ^ 10 := by gcongr; linarith
            nlinarith [show (k + 7 : ℝ) ^ 12 = (k + 7) ^ 10 * (k + 7) ^ 2 by ring,
              sq_nonneg (k + 7 : ℝ), Nat.cast_nonneg (α := ℝ) k]
      _ = (1 / 6 - 1 / (n + 6 : ℝ)) / 7 ^ 10 := by
          rw [← Finset.sum_div, Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / (k + 6))]; norm_num
      _ ≤ 1 / 6 / 7 ^ 10 := div_le_div_of_nonneg_right
          (by linarith [show (0 : ℝ) ≤ 1 / (n + 6 : ℝ) by positivity]) (by positivity)
  have hgtail : ∑' k, g (k + 6) ≤ 1 / 6 / 7 ^ 10 := tsum_le_of_sum_range_le (fun _ => hg0 _) hbd
  have hgs6 : Summable fun k => g (k + 6) := summable_of_sum_range_le (fun _ => hg0 _) hbd
  have hgs : Summable g := (summable_nat_add_iff 6).1 hgs6
  have hfg : ∀ k, ‖f k‖ ≤ g k := fun k => by
    dsimp only [f, g]
    have hchi : |chi (k + 1)| ≤ 1 := by
      simp only [chi, legendreSym, quadraticChar_apply, quadraticCharFun]
      split_ifs <;> norm_num
    rw [norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right hchi (by positivity)
  have hfs : Summable f := hgs.of_norm_bounded hfg
  have hZ : ∑' k, g k = 2177318012662438338881 / 2176782336000000000000 + ∑' k, g (k + 6) :=
    (hgs.sum_add_tsum_nat_add 6).symm.trans (by congr 1; simp [g, Finset.sum_range_succ]; norm_num)
  have hS : s 6 = 990434158249 / 990677827584 + ∑' k, f (k + 6) :=
    (hfs.sum_add_tsum_nat_add 6).symm.trans
      (by congr 1; simp [f, Finset.sum_range_succ]; norm_num [chi])
  have hfn : Summable fun k => ‖f (k + 6)‖ := (summable_nat_add_iff 6).2 hfs.norm
  have hft : -(1 / 6 / 7 ^ 10) ≤ ∑' k, f (k + 6) ∧ ∑' k, f (k + 6) ≤ 1 / 6 / 7 ^ 10 :=
    abs_le.1 <| (norm_eq_abs _).symm.trans_le <|
      (norm_tsum_le_tsum_norm hfn).trans ((hfn.tsum_le_tsum (fun _ => hfg _) hgs6).trans hgtail)
  have hre : s 6 * sqrt 5 ^ 23 / (24 * ∑' k, g k) = (m : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast, ← hm, b, show e 6 = 23 by rfl,
      show (2 : ℂ) * (6 : ℕ) = 12 by norm_num, zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
    push_cast; simp [g]
  have hsq : sqrt 5 ^ 23 = 5 ^ 11 * sqrt 5 := by
    rw [show (23 : ℕ) = 2 * 11 + 1 by rfl, pow_succ, pow_mul, sq_sqrt (by norm_num)]
  have hsq_lo : (219602 / 98209 : ℝ) < sqrt 5 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have hsq_hi : sqrt 5 < 2889 / 1292 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have hgt0 : 0 ≤ ∑' k, g (k + 6) := tsum_nonneg fun _ => hg0 _
  have hm1 : ((4547054 : ℤ) : ℝ) < m := by
    rw [← hre, lt_div_iff₀ (by linarith), hsq]; push_cast
    nlinarith [show 990434158249 / 990677827584 - 1 / 6 / 7 ^ 10 ≤ s 6 by linarith]
  have hm2 : (m : ℝ) < ((4547055 : ℤ) : ℝ) := by
    rw [← hre, div_lt_iff₀ (by linarith), hsq]; push_cast
    nlinarith [show s 6 ≤ 990434158249 / 990677827584 + 1 / 6 / 7 ^ 10 by linarith]
  norm_cast at hm1 hm2
  omega

end OMA.P_oeis_a294089_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a294089_c2.main :=
  OMA.P_oeis_a294089_c2.rational
