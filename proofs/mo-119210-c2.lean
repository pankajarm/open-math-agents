import OMAStatements.S_mo_119210_c2
import Mathlib

open OMA.S_mo_119210_c2 ArithmeticFunction

namespace PrimeZetaInv

private lemma moebius_sum (k : ℕ+) :
    ∑ x ∈ Nat.divisorsAntidiagonal k, moebius x.2 = if (k : ℕ) = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f k) coe_zeta_mul_moebius
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro x hx
  have : x.1 ≠ 0 := by
    rintro h0
    have := Nat.mem_divisorsAntidiagonal.mp hx
    rw [h0, zero_mul] at this
    exact this.2 this.1.symm
  simp [ArithmeticFunction.zeta_apply, this]

/-- the double family behind Möbius inversion -/
private noncomputable def T (g : ℕ+ → ℝ) (x : ℕ+ × ℕ+) : ℝ :=
  1 / (x.1 : ℝ) * (((moebius x.2 : ℤ) : ℝ) / (x.2 : ℝ) * g (x.1 * x.2))

private lemma T_sigma (g : ℕ+ → ℝ) (k : ℕ+) (x : Nat.divisorsAntidiagonal k) :
    T g (sigmaAntidiagonalEquivProd ⟨k, x⟩) = ((moebius x.1.2 : ℤ) : ℝ) * (g k / k) := by
  have h : (divisorsAntidiagonalFactors k x).1 * (divisorsAntidiagonalFactors k x).2 = k :=
    PNat.coe_injective (divisorsAntidiagonalFactors_eq x)
  have h' : ((divisorsAntidiagonalFactors k x).1 : ℝ) * ((divisorsAntidiagonalFactors k x).2 : ℝ) = k := by
    exact_mod_cast congrArg (fun n : ℕ+ => (n : ℕ)) h
  change T g (divisorsAntidiagonalFactors k x) = _
  have hm : moebius (divisorsAntidiagonalFactors k x).2 = moebius x.1.2 := rfl
  rw [T, h, hm, ← h']
  have h1 : ((divisorsAntidiagonalFactors k x).1 : ℝ) ≠ 0 := by positivity
  have h2 : ((divisorsAntidiagonalFactors k x).2 : ℝ) ≠ 0 := by positivity
  field_simp

private lemma T_hasSum (g : ℕ+ → ℝ) (hg : Summable fun k => |g k|) : HasSum (T g) (g 1) := by
  have sm : Summable (fun x => T g (sigmaAntidiagonalEquivProd x)) := by
    apply Summable.of_norm
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => Summable.of_finite, hg.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) ?_⟩
    intro k
    have kp : (0 : ℝ) < k := by positivity
    rw [tsum_fintype]
    calc ∑ x, ‖T g (sigmaAntidiagonalEquivProd ⟨k, x⟩)‖ ≤
          ∑ x : Nat.divisorsAntidiagonal k, |g k| / k := by
          apply Finset.sum_le_sum
          intro x _
          rw [T_sigma, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos kp]
          have : |((moebius x.1.2 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          exact mul_le_of_le_one_left (by positivity) this
      _ = ((k : ℕ).divisors.card : ℝ) * (|g k| / k) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
            ← Nat.map_div_right_divisors, Finset.card_map]
      _ ≤ (k : ℝ) * (|g k| / k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.card_divisors_le_self k
      _ = |g k| := by field_simp
  rw [← sigmaAntidiagonalEquivProd.hasSum_iff]
  have hs := sm.hasSum
  have h2 := hs.sigma (fun k => (Summable.of_finite (f := fun x => T g (sigmaAntidiagonalEquivProd ⟨k, x⟩))).hasSum)
  have val (k : ℕ+) : ∑' x, T g (sigmaAntidiagonalEquivProd ⟨k, x⟩) = if k = 1 then g 1 else 0 := by
    rw [tsum_fintype]
    simp only [T_sigma]
    rw [← Finset.sum_mul, Finset.sum_coe_sort (Nat.divisorsAntidiagonal k)
      (fun x => ((moebius x.2 : ℤ) : ℝ)), ← Int.cast_sum, moebius_sum]
    by_cases h : k = 1
    · subst h; simp
    · have : (k : ℕ) ≠ 1 := fun e => h (PNat.coe_injective e)
      simp [h, this]
  simp only [val] at h2
  have h3 := hasSum_ite_eq (1 : ℕ+) (g 1)
  have := h2.unique h3
  rw [this] at hs
  exact hs

/-- powers of the bases `2, 3, 4, …` are summable jointly -/
private lemma pairs {s : ℝ} (hs : 1 < s) :
    Summable (fun q : ℕ × ℕ+ => (((q.1 + 2 : ℕ) : ℝ) ^ (-s)) ^ (q.2 : ℕ)) := by
  have x0 (n : ℕ) : 0 ≤ (((n + 2 : ℕ) : ℝ) ^ (-s)) := by positivity
  have x2 (n : ℕ) : (((n + 2 : ℕ) : ℝ) ^ (-s)) ≤ 1 / 2 := by
    calc (((n + 2 : ℕ) : ℝ) ^ (-s)) ≤ ((n + 2 : ℕ) : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by linarith)
      _ = 1 / ((n + 2 : ℕ) : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 2 := by
          apply one_div_le_one_div_of_le (by norm_num)
          push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have inner (n : ℕ) : HasSum (fun k : ℕ+ => (((n + 2 : ℕ) : ℝ) ^ (-s)) ^ (k : ℕ))
      ((((n + 2 : ℕ) : ℝ) ^ (-s)) * (1 - ((n + 2 : ℕ) : ℝ) ^ (-s))⁻¹) := by
    rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
    have := (hasSum_geometric_of_lt_one (x0 n) (by linarith [x2 n])).mul_left (((n + 2 : ℕ) : ℝ) ^ (-s))
    refine this.congr_fun ?_
    intro k
    simp [pow_succ']
  rw [summable_prod_of_nonneg (fun q => pow_nonneg (x0 q.1) _)]
  refine ⟨fun n => (inner n).summable, ?_⟩
  have base : Summable (fun n : ℕ => 2 * ((n + 2 : ℕ) : ℝ) ^ (-s)) :=
    ((summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by linarith : -s < -1))).mul_left 2
  refine base.of_nonneg_of_le (fun n => tsum_nonneg fun k => pow_nonneg (x0 n) _) ?_
  intro n
  rw [(inner n).tsum_eq, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (x0 n)
  rw [inv_le_comm₀ (by linarith [x2 n]) (by norm_num)]
  linarith [x2 n]

private lemma primePairs {s : ℝ} (hs : 1 < s) :
    Summable (fun q : Nat.Primes × ℕ+ => (((q.1 : ℕ) : ℝ) ^ (-s)) ^ (q.2 : ℕ)) := by
  let j : Nat.Primes × ℕ+ → ℕ × ℕ+ := fun q => ((q.1 : ℕ) - 2, q.2)
  have hj : Function.Injective j := by
    rintro ⟨p, k⟩ ⟨q, l⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hp := p.2.two_le
    have hq := q.2.two_le
    have : (p : ℕ) = q := by simp only [j] at h1; omega
    exact Prod.ext (Subtype.ext this) h2
  refine ((pairs hs).comp_injective hj).congr ?_
  rintro ⟨p, k⟩
  have : (p : ℕ) - 2 + 2 = p := Nat.sub_add_cancel p.2.two_le
  simp only [Function.comp, j, this]

private lemma pw (p : Nat.Primes) (k : ℕ+) (s : ℝ) :
    ((p : ℕ) : ℝ) ^ (-((k : ℝ) * s)) = (((p : ℕ) : ℝ) ^ (-s)) ^ (k : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

private lemma P_summable {s : ℝ} (hs : 1 < s) : Summable (fun k : ℕ+ => primeZeta (k * s)) := by
  have := (primePairs hs).prod_symm.prod
  refine this.congr ?_
  intro k
  exact tsum_congr fun p => (pw p k s).symm

private lemma x_le {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    0 < ((p : ℕ) : ℝ) ^ (-s) ∧ ((p : ℕ) : ℝ) ^ (-s) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  refine ⟨by positivity, ?_⟩
  calc ((p : ℕ) : ℝ) ^ (-s) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = 1 / ((p : ℕ) : ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2

/-- the Euler product in logarithmic form at a real point -/
private lemma log_eq {s : ℝ} (hs : 1 < s) :
    logZeta s = ∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) := by
  have h := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) (by simpa using hs)
  have e (p : Nat.Primes) : -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))) =
      ((-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) : ℝ) : ℂ) := by
    have := (x_le hs p).2
    rw [Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
  rw [tsum_congr e, ← Complex.ofReal_tsum, ← Complex.ofReal_exp] at h
  rw [logZeta, ← h, Complex.ofReal_re, Real.log_exp]

private lemma term {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    HasSum (fun k : ℕ+ => 1 / (k : ℝ) * x ^ (k : ℕ)) (-Real.log (1 - x)) := by
  rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
  refine (Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_pos h0]; linarith)).congr_fun ?_
  intro k
  simp [div_eq_inv_mul]

private lemma logZeta_hasSum {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ+ => 1 / (n : ℝ) * primeZeta (n * s)) (logZeta s) := by
  have sm : Summable (fun q : Nat.Primes × ℕ+ => 1 / (q.2 : ℝ) * (((q.1 : ℕ) : ℝ) ^ (-s)) ^ (q.2 : ℕ)) := by
    refine (primePairs hs).of_nonneg_of_le (fun q => by positivity) ?_
    intro q
    apply mul_le_of_le_one_left (by positivity)
    rw [div_le_one (by positivity)]
    exact_mod_cast (PNat.one_le q.2)
  have a : HasSum (fun p : Nat.Primes => -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)))
      (∑' q : Nat.Primes × ℕ+, 1 / (q.2 : ℝ) * (((q.1 : ℕ) : ℝ) ^ (-s)) ^ (q.2 : ℕ)) :=
    sm.hasSum.prod_fiberwise fun p => term (x_le hs p).1 (x_le hs p).2
  have v := a.tsum_eq
  rw [← log_eq hs, ← (Equiv.prodComm ℕ+ Nat.Primes).tsum_eq] at v
  have sm' : Summable (fun q : ℕ+ × Nat.Primes => 1 / (q.1 : ℝ) * (((q.2 : ℕ) : ℝ) ^ (-s)) ^ (q.1 : ℕ)) :=
    sm.prod_symm
  have b := sm'.hasSum.prod_fiberwise fun k => (sm'.prod_factor k).hasSum
  rw [v]
  refine b.congr_fun ?_
  intro k
  rw [primeZeta, ← tsum_mul_left]
  exact tsum_congr fun p => by rw [pw]

private lemma logZeta_nonneg {s : ℝ} (hs : 1 < s) : 0 ≤ logZeta s := by
  rw [log_eq hs]
  refine tsum_nonneg fun p => ?_
  have := x_le hs p
  have := Real.log_nonpos (x := 1 - ((p : ℕ) : ℝ) ^ (-s)) (by linarith) (by linarith)
  linarith

private lemma P_nonneg (s : ℝ) : 0 ≤ primeZeta s := tsum_nonneg fun p => by positivity

private lemma one_lt_mul {s : ℝ} (hs : 1 < s) (k : ℕ+) : 1 < (k : ℝ) * s := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast (PNat.one_le k)
  nlinarith

private lemma logZeta_le {s : ℝ} (hs : 1 < s) : logZeta s ≤ 2 * primeZeta s := by
  rw [log_eq hs, primeZeta, ← tsum_mul_left]
  have sP : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have bd (p : Nat.Primes) : -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) ≤ 2 * ((p : ℕ) : ℝ) ^ (-s) := by
    obtain ⟨h0, h1⟩ := x_le hs p
    have h := Real.one_sub_inv_le_log_of_pos (x := 1 - ((p : ℕ) : ℝ) ^ (-s)) (by linarith)
    have h3 : (1 - ((p : ℕ) : ℝ) ^ (-s))⁻¹ ≤ 1 + 2 * ((p : ℕ) : ℝ) ^ (-s) := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have nn (p : Nat.Primes) : 0 ≤ -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) := by
    have := x_le hs p
    have := Real.log_nonpos (x := 1 - ((p : ℕ) : ℝ) ^ (-s)) (by linarith) (by linarith)
    linarith
  exact Summable.tsum_le_tsum bd ((sP.mul_left 2).of_nonneg_of_le nn bd) (sP.mul_left 2)

private lemma logZeta_summable {s : ℝ} (hs : 1 < s) : Summable (fun n : ℕ+ => |logZeta (n * s)|) := by
  refine ((P_summable hs).mul_left 2).of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
  rw [abs_of_nonneg (logZeta_nonneg (one_lt_mul hs k))]
  exact logZeta_le (one_lt_mul hs k)

private lemma P_hasSum {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ+ => ((moebius n : ℤ) : ℝ) / (n : ℝ) * logZeta (n * s)) (primeZeta s) := by
  have h := T_hasSum (fun k => primeZeta (k * s)) (by
    refine (P_summable hs).congr fun k => ?_
    rw [abs_of_nonneg (P_nonneg _)])
  have b := (Equiv.prodComm ℕ+ ℕ+).hasSum_iff.mpr h
  have c := b.prod_fiberwise (g := fun n : ℕ+ => ((moebius n : ℤ) : ℝ) / (n : ℝ) * logZeta (n * s)) fun n => by
    refine ((logZeta_hasSum (one_lt_mul hs n)).mul_left (((moebius n : ℤ) : ℝ) / (n : ℝ))).congr_fun fun m => ?_
    simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, T, PNat.mul_coe, Nat.cast_mul, mul_assoc]
    ring
  simpa using c

private lemma compare (f : ℝ → ℝ) (hf : ∀ s : ℝ, 1 < s → Summable (fun n : ℕ+ => |f (n * s)|))
    (h : ∀ s : ℝ, 1 < s → ∑' n : ℕ+, ((moebius n : ℤ) : ℝ) / (n : ℝ) * f (n * s) = primeZeta s)
    {s : ℝ} (hs : 1 < s) : f s = logZeta s := by
  have t := T_hasSum (fun k => f (k * s)) (hf s hs)
  have c := t.prod_fiberwise fun m => (t.summable.prod_factor m).hasSum
  have e (m : ℕ+) : ∑' n : ℕ+, T (fun k => f (k * s)) (m, n) = 1 / (m : ℝ) * primeZeta (m * s) := by
    rw [← h _ (one_lt_mul hs m), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [T, PNat.mul_coe, Nat.cast_mul]
    rw [mul_comm (m : ℝ) (n : ℝ), mul_assoc (n : ℝ)]
  simp only [e] at c
  simpa using c.unique (logZeta_hasSum hs)

end PrimeZetaInv

open PrimeZetaInv in
theorem OMA.solution : type_of% @OMA.S_mo_119210_c2.main := by
  refine ⟨fun s hs => ⟨P_hasSum hs, logZeta_hasSum hs, logZeta_summable hs⟩,
    fun f hf h s hs n => compare f hf h (one_lt_mul hs n), ?_⟩
  -- add `1` at `n = 1` and `2` at `n = 2`; the weights `1` and `-1/2` cancel them
  refine ⟨fun n s => logZeta (n * s) + ((if n = 1 then 1 else 0) + (if n = 2 then 2 else 0)), fun s hs => ⟨?_, ?_, ?_⟩⟩
  · apply Summable.abs
    exact (logZeta_summable hs).of_abs.add
      ((hasSum_ite_eq (1 : ℕ+) (1 : ℝ)).summable.add (hasSum_ite_eq (2 : ℕ+) (2 : ℝ)).summable)
  · have h := (P_hasSum hs).add ((hasSum_ite_eq (1 : ℕ+) (1 : ℝ)).add (hasSum_ite_eq (2 : ℕ+) (-1 : ℝ)))
    rw [show primeZeta s + (1 + -1) = primeZeta s by ring] at h
    refine h.congr_fun fun n => ?_
    have m2 : moebius 2 = -1 := moebius_apply_prime Nat.prime_two
    by_cases h1 : n = 1
    · subst h1
      have : (1 : ℕ+) ≠ 2 := by decide
      simp [this]
    · by_cases h2 : n = 2
      · subst h2
        have : ((2 : ℕ+) : ℕ) = 2 := rfl
        simp [h1, m2]
        ring
      · simp [h1, h2]
  · have : (1 : ℕ+) ≠ 2 := by decide
    simp [this]
