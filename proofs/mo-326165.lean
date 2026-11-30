import OMAStatements.S_mo_326165
import Mathlib

namespace OMA.S_mo_326165.Proof

open Real MeasureTheory Filter Topology Set

/-- The integral kernel `u(lam, x) = ∫ t in Ioi 0, exp (-t^2 - 2*t*x) * t^(-lam - 1)`. -/
private noncomputable def uInt (lam x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1)

private lemma real_hasSum_exp (z : ℝ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z

private lemma aestronglyMeasurable_exp_rpow (c p : ℝ) :
    AEStronglyMeasurable (fun t : ℝ => exp (-t ^ 2 + c * t) * t ^ p)
      (volume.restrict (Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  have h1 : ContinuousOn (fun t : ℝ => exp (-t ^ 2 + c * t)) (Ioi (0 : ℝ)) := by
    exact (Continuous.continuousOn (by fun_prop))
  have h2 : ContinuousOn (fun t : ℝ => t ^ p) (Ioi (0 : ℝ)) :=
    fun t ht => (continuousAt_rpow_const t p (Or.inl (mem_Ioi.mp ht).ne')).continuousWithinAt
  exact h1.mul h2

private lemma aestronglyMeasurable_exp_sub_rpow (x p : ℝ) :
    AEStronglyMeasurable (fun t : ℝ => exp (-t ^ 2 - 2 * t * x) * t ^ p)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have heq : (fun t : ℝ => exp (-t ^ 2 - 2 * t * x) * t ^ p) =
      fun t => exp (-t ^ 2 + (-2 * x) * t) * t ^ p := by
    ext t; congr 2; ring
  rw [heq]
  exact aestronglyMeasurable_exp_rpow (-2 * x) p

private lemma integrableOn_exp_sq_mul_rpow (c p : ℝ) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => exp (-t ^ 2 + c * t) * t ^ p) (Ioi (0 : ℝ)) := by
  have hgam : IntegrableOn (fun t : ℝ => exp (-t) * t ^ ((p + 1) - 1)) (Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent (by linarith)
  have hdom : IntegrableOn (fun t : ℝ => exp ((c + 1) ^ 2 / 4) * (exp (-t) * t ^ p)) (Ioi (0 : ℝ)) := by
    have hgam' : IntegrableOn (fun t : ℝ => exp (-t) * t ^ p) (Ioi (0 : ℝ)) := by
      simpa [add_sub_cancel_right] using hgam
    exact hgam'.const_mul _
  refine hdom.mono' (aestronglyMeasurable_exp_rpow c p) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg ht0 p))]
  have hexp_le : -t ^ 2 + c * t ≤ (c + 1) ^ 2 / 4 - t := by
    have hsq : 0 ≤ (t - (c + 1) / 2) ^ 2 := sq_nonneg _
    linarith
  calc exp (-t ^ 2 + c * t) * t ^ p
      ≤ exp ((c + 1) ^ 2 / 4 - t) * t ^ p :=
        mul_le_mul_of_nonneg_right (exp_le_exp.mpr hexp_le) (rpow_nonneg ht0 p)
    _ = exp ((c + 1) ^ 2 / 4) * (exp (-t) * t ^ p) := by
        rw [sub_eq_add_neg, exp_add]; ring

private lemma integrableOn_exp_sub_mul_rpow (x p : ℝ) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => exp (-t ^ 2 - 2 * t * x) * t ^ p) (Ioi (0 : ℝ)) := by
  have heq : (fun t : ℝ => exp (-t ^ 2 - 2 * t * x) * t ^ p) =
      fun t => exp (-t ^ 2 + (-2 * x) * t) * t ^ p := by
    ext t; congr 2; ring
  rw [heq]
  exact integrableOn_exp_sq_mul_rpow (-2 * x) p hp

private lemma integral_exp_neg_sq_mul_rpow {p : ℝ} (hp : -1 < p) :
    ∫ t in Ioi (0 : ℝ), exp (-t ^ 2) * t ^ p = Gamma ((p + 1) / 2) / 2 := by
  have hs : 0 < (p + 1) / 2 := by linarith
  have hgam := Gamma_eq_integral hs
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ => exp (-y) * y ^ ((p + 1) / 2 - 1)) (p := (2 : ℝ)) (by norm_num)
  have hcongr :
      ∫ t in Ioi (0 : ℝ), ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) •
          (exp (-(t ^ (2 : ℝ))) * (t ^ (2 : ℝ)) ^ ((p + 1) / 2 - 1)) =
      ∫ t in Ioi (0 : ℝ), 2 * (exp (-t ^ 2) * t ^ p) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := ht
    have ht2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := rpow_two t
    have hpow1 : t ^ ((2 : ℝ) - 1) = t := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
    have hpow2 : (t ^ (2 : ℝ)) ^ ((p + 1) / 2 - 1) = t ^ (p - 1) := by
      rw [← rpow_mul ht0.le]
      congr 1; ring
    have hmul : t * t ^ (p - 1) = t ^ p := by
      calc t * t ^ (p - 1) = t ^ (1 : ℝ) * t ^ (p - 1) := by rw [rpow_one]
        _ = t ^ (1 + (p - 1)) := (rpow_add ht0 1 (p - 1)).symm
        _ = t ^ p := by congr 1; ring
    rw [smul_eq_mul, hpow1, hpow2, ht2]
    calc 2 * t * (exp (-t ^ 2) * t ^ (p - 1))
        = 2 * (exp (-t ^ 2) * (t * t ^ (p - 1))) := by ring
      _ = 2 * (exp (-t ^ 2) * t ^ p) := by rw [hmul]
  rw [hcongr, integral_const_mul] at hsub
  linarith

private lemma ascPochhammer_eval_succ (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval a = (ascPochhammer ℝ n).eval a * (a + n) := by
  induction n with
  | zero => simp [ascPochhammer]
  | succ k _ =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]

private lemma gamma_add_nat_eq_pochhammer {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Gamma (s + n) = (ascPochhammer ℝ n).eval s * Gamma s := by
  induction n with
  | zero => simp [ascPochhammer]
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity), ih, ascPochhammer_eval_succ]
    ring

private lemma factorial_two_mul_eq (k : ℕ) :
    ((2 * k).factorial : ℝ) = (4 : ℝ) ^ k * (k.factorial : ℝ) * (ascPochhammer ℝ k).eval (1 / 2) := by
  induction k with
  | zero => simp [ascPochhammer]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ,
      ascPochhammer_eval_succ]
    push_cast
    ring

private lemma factorial_two_mul_add_one_eq (k : ℕ) :
    ((2 * k + 1).factorial : ℝ) = (4 : ℝ) ^ k * (k.factorial : ℝ) * (ascPochhammer ℝ k).eval (3 / 2) := by
  induction k with
  | zero => simp [ascPochhammer]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
      show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ,
      ascPochhammer_eval_succ]
    push_cast
    ring

private lemma ascPochhammer_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp [ascPochhammer]
  | succ k ih =>
    rw [ascPochhammer_eval_succ]
    exact mul_pos ih (by positivity)

private lemma uInt_eq_gamma_mul_hermiteH {lam : ℝ} (hlam : lam < 0) (x : ℝ) :
    uInt lam x = Gamma (-lam) * hermiteH lam x := by
  let F : ℕ → ℝ → ℝ := fun n t => ((-2 * x) ^ n / (n.factorial : ℝ)) * (exp (-t ^ 2) * t ^ ((n : ℝ) - lam - 1))
  let B : ℕ → ℝ → ℝ := fun n t => ((2 * |x|) ^ n / (n.factorial : ℝ)) * (exp (-t ^ 2) * t ^ ((n : ℝ) - lam - 1))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) := fun n => by
    have h0 := aestronglyMeasurable_exp_rpow 0 ((n : ℝ) - lam - 1)
    have h1 : AEStronglyMeasurable (fun t : ℝ => exp (-t ^ 2) * t ^ ((n : ℝ) - lam - 1))
        (volume.restrict (Ioi (0 : ℝ))) := by
      simpa using h0
    exact h1.const_mul _
  have hB_bound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ‖F n t‖ ≤ B n t := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hmul_abs : |-2 * x| = 2 * |x| := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [F, B, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hmul_abs,
      abs_of_pos hfac, abs_of_pos (exp_pos _), abs_of_pos (rpow_pos_of_pos ht _)]
    exact le_rfl
  have hB_hasSum : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun n => B n t) (exp (-t ^ 2 + (2 * |x|) * t) * t ^ (-lam - 1)) := by
    intro t ht
    have h1 := real_hasSum_exp ((2 * |x|) * t)
    have h2 := h1.mul_right (exp (-t ^ 2) * t ^ (-lam - 1))
    have hEq : (fun n : ℕ => ((2 * |x|) * t) ^ n / (n.factorial : ℝ) * (exp (-t ^ 2) * t ^ (-lam - 1))) =
        fun n => B n t := by
      ext n
      dsimp only [B]
      rw [mul_pow (2 * |x|) t n]
      have ht_pow : t ^ n * t ^ (-lam - 1) = t ^ ((n : ℝ) - lam - 1) := by
        rw [← rpow_natCast t n, ← rpow_add ht]
        congr 1; ring
      calc (2 * |x|) ^ n * t ^ n / (n.factorial : ℝ) * (exp (-t ^ 2) * t ^ (-lam - 1))
          = (2 * |x|) ^ n / (n.factorial : ℝ) * (exp (-t ^ 2) * (t ^ n * t ^ (-lam - 1))) := by ring
        _ = (2 * |x|) ^ n / (n.factorial : ℝ) * (exp (-t ^ 2) * t ^ ((n : ℝ) - lam - 1)) := by
            rw [ht_pow]
    rw [hEq] at h2
    have hrhs : exp (2 * |x| * t) * (exp (-t ^ 2) * t ^ (-lam - 1)) =
        exp (-t ^ 2 + 2 * |x| * t) * t ^ (-lam - 1) := by
      rw [← mul_assoc, ← exp_add]; ring_nf
    rwa [hrhs] at h2
  have hB_summable : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), Summable (fun n => B n t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hB_hasSum t ht).summable
  have hB_int : Integrable (fun t => ∑' n, B n t) (volume.restrict (Ioi (0 : ℝ))) := by
    have hmain := integrableOn_exp_sq_mul_rpow (2 * |x|) (-lam - 1) (by linarith)
    refine hmain.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((hB_hasSum t ht).tsum_eq).symm
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasSum (fun n => F n t) (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 := real_hasSum_exp ((-2 * x) * t)
    have h2 := h1.mul_right (exp (-t ^ 2) * t ^ (-lam - 1))
    have hEq : (fun n : ℕ => ((-2 * x) * t) ^ n / (n.factorial : ℝ) * (exp (-t ^ 2) * t ^ (-lam - 1))) =
        fun n => F n t := by
      ext n
      dsimp only [F]
      rw [mul_pow (-2 * x) t n]
      have ht_pow : t ^ n * t ^ (-lam - 1) = t ^ ((n : ℝ) - lam - 1) := by
        rw [← rpow_natCast t n, ← rpow_add ht]
        congr 1; ring
      calc (-2 * x) ^ n * t ^ n / (n.factorial : ℝ) * (exp (-t ^ 2) * t ^ (-lam - 1))
          = (-2 * x) ^ n / (n.factorial : ℝ) * (exp (-t ^ 2) * (t ^ n * t ^ (-lam - 1))) := by ring
        _ = (-2 * x) ^ n / (n.factorial : ℝ) * (exp (-t ^ 2) * t ^ ((n : ℝ) - lam - 1)) := by
            rw [ht_pow]
    rw [hEq] at h2
    have hrhs : exp (-2 * x * t) * (exp (-t ^ 2) * t ^ (-lam - 1)) =
        exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1) := by
      rw [← mul_assoc, ← exp_add]; ring_nf
    rwa [hrhs] at h2
  have hsum : HasSum (fun n : ℕ => ∫ t in Ioi (0 : ℝ), F n t) (uInt lam x) :=
    hasSum_integral_of_dominated_convergence B hF_meas hB_bound hB_summable hB_int hF_lim
  let term : ℕ → ℝ := fun n => ((-2 * x) ^ n / (n.factorial : ℝ)) * (Gamma (((n : ℝ) - lam) / 2) / 2)
  have hterm : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), F n t = term n := by
    intro n
    dsimp only [F, term]
    rw [integral_const_mul, integral_exp_neg_sq_mul_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    congr 2; ring_nf
  have hsum' : HasSum term (uInt lam x) := by
    simpa only [hterm] using hsum
  have hsum_even : Summable (fun k : ℕ => term (2 * k)) :=
    hsum'.summable.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have hsum_odd : Summable (fun k : ℕ => term (2 * k + 1)) :=
    hsum'.summable.comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)))
  have hsplit : uInt lam x = (∑' k : ℕ, term (2 * k)) + (∑' k : ℕ, term (2 * k + 1)) := by
    rw [← hsum'.tsum_eq]
    exact (hsum_even.hasSum.even_add_odd hsum_odd.hasSum).tsum_eq
  have heven_eq :
      (∑' k : ℕ, term (2 * k)) = (Gamma (-lam / 2) / 2) * kummerM (-lam / 2) (1 / 2) (x ^ 2) := by
    rw [kummerM, ← tsum_mul_left]
    congr 1; ext k
    dsimp only [term]
    have hg : Gamma ((((2 * k : ℕ) : ℝ) - lam) / 2) =
        (ascPochhammer ℝ k).eval (-lam / 2) * Gamma (-lam / 2) := by
      have harg : (((2 * k : ℕ) : ℝ) - lam) / 2 = -lam / 2 + (k : ℝ) := by push_cast; ring
      rw [harg, gamma_add_nat_eq_pochhammer (by linarith)]
    rw [hg, factorial_two_mul_eq k]
    have hpow : (-2 * x) ^ (2 * k) = (4 : ℝ) ^ k * (x ^ 2) ^ k := by
      rw [pow_mul, mul_pow, show (-2 : ℝ) ^ 2 = 4 by norm_num, mul_pow]
    rw [hpow]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hp : (ascPochhammer ℝ k).eval (1 / 2) ≠ 0 := (ascPochhammer_pos (by norm_num) k).ne'
    field_simp [h4, hfk, hp]
  have hodd_eq :
      (∑' k : ℕ, term (2 * k + 1)) =
        (-x * Gamma ((1 - lam) / 2)) * kummerM ((1 - lam) / 2) (3 / 2) (x ^ 2) := by
    rw [kummerM, ← tsum_mul_left]
    congr 1; ext k
    dsimp only [term]
    have hg : Gamma ((((2 * k + 1 : ℕ) : ℝ) - lam) / 2) =
        (ascPochhammer ℝ k).eval ((1 - lam) / 2) * Gamma ((1 - lam) / 2) := by
      have harg : (((2 * k + 1 : ℕ) : ℝ) - lam) / 2 = (1 - lam) / 2 + (k : ℝ) := by push_cast; ring
      rw [harg, gamma_add_nat_eq_pochhammer (by linarith)]
    rw [hg, factorial_two_mul_add_one_eq k]
    have hpow : (-2 * x) ^ (2 * k + 1) = (-2 * x) * ((4 : ℝ) ^ k * (x ^ 2) ^ k) := by
      rw [pow_succ, pow_mul, mul_pow, show (-2 : ℝ) ^ 2 = 4 by norm_num, mul_pow]
      ring
    rw [hpow]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hp : (ascPochhammer ℝ k).eval (3 / 2) ≠ 0 := (ascPochhammer_pos (by norm_num) k).ne'
    field_simp [h4, hfk, hp]
  rw [hsplit, heven_eq, hodd_eq, hermiteH]
  have hdup := Real.Gamma_mul_Gamma_add_half (-lam / 2)
  have hdup1 : -lam / 2 + 1 / 2 = (1 - lam) / 2 := by ring
  have hdup2 : 2 * (-lam / 2) = -lam := by ring
  rw [hdup1, hdup2] at hdup
  have hdup3 : 1 - -lam = lam + 1 := by ring
  rw [hdup3] at hdup
  have h2pow : (2 : ℝ) ^ (lam + 1) = (2 : ℝ) ^ lam * 2 := by
    rw [rpow_add (by norm_num : (0 : ℝ) < 2), rpow_one]
  rw [h2pow] at hdup
  have hg1 : Gamma (-lam / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hg2 : Gamma ((1 - lam) / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hcoeff1 : Gamma (-lam) * ((2 : ℝ) ^ lam * √π / Gamma ((1 - lam) / 2)) = Gamma (-lam / 2) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_div_assoc', div_mul_eq_mul_div,
      div_eq_iff hg2]
    linarith [hdup]
  have hcoeff2 : Gamma (-lam) * ((2 : ℝ) ^ lam * √π * 2 / Gamma (-lam / 2)) = Gamma ((1 - lam) / 2) := by
    rw [mul_div_assoc', div_eq_iff hg1]
    linarith [hdup]
  calc Gamma (-lam / 2) / 2 * kummerM (-lam / 2) (1 / 2) (x ^ 2) +
        -x * Gamma ((1 - lam) / 2) * kummerM ((1 - lam) / 2) (3 / 2) (x ^ 2)
      = (Gamma (-lam) * ((2 : ℝ) ^ lam * √π / Gamma ((1 - lam) / 2))) *
          kummerM (-lam / 2) (1 / 2) (x ^ 2) -
        x * (Gamma (-lam) * ((2 : ℝ) ^ lam * √π * 2 / Gamma (-lam / 2))) *
          kummerM ((1 - lam) / 2) (3 / 2) (x ^ 2) := by
          rw [hcoeff1, hcoeff2]; ring
    _ = Gamma (-lam) * ((2 : ℝ) ^ lam * √π *
          (kummerM (-lam / 2) (1 / 2) (x ^ 2) / Gamma ((1 - lam) / 2) -
            2 * x * kummerM ((1 - lam) / 2) (3 / 2) (x ^ 2) / Gamma (-lam / 2))) := by
          ring

private lemma hasDerivAt_exp_int {p : ℝ} (hp : -1 < p) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ p)
      (-2 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x₀) * t ^ (p + 1)) x₀ := by
  let s : Set ℝ := Metric.ball x₀ 1
  have hs : s ∈ nhds x₀ := Metric.ball_mem_nhds x₀ (by norm_num)
  let F : ℝ → ℝ → ℝ := fun x t => exp (-t ^ 2 - 2 * t * x) * t ^ p
  let F' : ℝ → ℝ → ℝ := fun x t => -2 * (exp (-t ^ 2 - 2 * t * x) * t ^ (p + 1))
  let bound : ℝ → ℝ := fun t => 2 * (exp (-t ^ 2 + (2 * (|x₀| + 1)) * t) * t ^ (p + 1))
  have hF_meas : ∀ᶠ x in nhds x₀, AEStronglyMeasurable (F x) (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall fun x => aestronglyMeasurable_exp_sub_rpow x p
  have hF_int : Integrable (F x₀) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_sub_mul_rpow x₀ p hp
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ioi (0 : ℝ))) :=
    (aestronglyMeasurable_exp_sub_rpow x₀ (p + 1)).const_mul (-2)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_exp_sq_mul_rpow (2 * (|x₀| + 1)) (p + 1) (by linarith)).const_mul 2
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ s, ‖F' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have hx_le : -2 * x ≤ 2 * (|x₀| + 1) := by
      have hdist : |x - x₀| < 1 := by simpa [s, Metric.mem_ball, Real.dist_eq] using hx
      have h1 : -x ≤ |x| := neg_le_abs x
      have h2 : |x| ≤ |x₀| + 1 := by
        have := abs_sub_abs_le_abs_sub x x₀
        linarith
      linarith
    have hexp : -t ^ 2 - 2 * t * x ≤ -t ^ 2 + 2 * (|x₀| + 1) * t := by
      have : (-2 * x) * t ≤ (2 * (|x₀| + 1)) * t := mul_le_mul_of_nonneg_right hx_le ht.le
      linarith
    simp only [F', bound, norm_mul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (exp_pos _),
      abs_of_pos (rpow_pos_of_pos ht _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hexp) (rpow_pos_of_pos ht _).le)
      (by norm_num)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ s, HasDerivAt (F · t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    have hlin : HasDerivAt (fun y : ℝ => -t ^ 2 - 2 * t * y) (-2 * t) x := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * t * y) (2 * t) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * t)
      have h2 : HasDerivAt (fun y : ℝ => -t ^ 2 - 2 * t * y) (0 - 2 * t) x :=
        (hasDerivAt_const x (-t ^ 2)).sub h1
      simpa [zero_sub] using h2
    have hexp : HasDerivAt (fun y : ℝ => exp (-t ^ 2 - 2 * t * y))
        (exp (-t ^ 2 - 2 * t * x) * (-2 * t)) x := hlin.exp
    have hmul := hexp.mul_const (t ^ p)
    have ht_pow : t * t ^ p = t ^ (p + 1) := by
      calc t * t ^ p = t ^ (1 : ℝ) * t ^ p := by rw [rpow_one]
        _ = t ^ (1 + p) := (rpow_add ht 1 p).symm
        _ = t ^ (p + 1) := by congr 1; ring
    have heq : exp (-t ^ 2 - 2 * t * x) * (-2 * t) * t ^ p = F' x t := by
      simp only [F']
      calc exp (-t ^ 2 - 2 * t * x) * (-2 * t) * t ^ p
          = -2 * (exp (-t ^ 2 - 2 * t * x) * (t * t ^ p)) := by ring
        _ = -2 * (exp (-t ^ 2 - 2 * t * x) * t ^ (p + 1)) := by rw [ht_pow]
    rwa [heq] at hmul
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hdiff).2
  simpa only [F, F', integral_const_mul] using hres

private lemma uInt_deriv {lam : ℝ} (hlam : lam < 0) (x : ℝ) :
    HasDerivAt (uInt lam) (-2 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ (-lam)) x := by
  have h := hasDerivAt_exp_int (p := -lam - 1) (by linarith) x
  rw [sub_add_cancel] at h
  exact h

private lemma uInt_deriv2 {lam : ℝ} (hlam : lam < 0) (x : ℝ) :
    HasDerivAt (deriv (uInt lam))
      (4 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ (-lam + 1)) x := by
  have heq : deriv (uInt lam) = fun y => -2 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * y) * t ^ (-lam) := by
    ext y
    exact (uInt_deriv hlam y).deriv
  rw [heq]
  have h := (hasDerivAt_exp_int (p := -lam) (by linarith) x).const_mul (-2)
  have hval : -2 * (-2 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ (-lam + 1)) =
      4 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ (-lam + 1) := by ring
  rwa [hval] at h

private lemma uInt_ode {lam : ℝ} (hlam : lam < 0) (x : ℝ) :
    deriv (deriv (uInt lam)) x - 2 * x * deriv (uInt lam) x + 2 * lam * uInt lam x = 0 := by
  rw [(uInt_deriv2 hlam x).deriv, (uInt_deriv hlam x).deriv]
  let G : ℝ → ℝ := fun t => exp (-t ^ 2 - 2 * t * x) * t ^ (-lam)
  let G' : ℝ → ℝ := fun t =>
    (-2 * t - 2 * x) * exp (-t ^ 2 - 2 * t * x) * t ^ (-lam) +
    (-lam) * exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1)
  have hG_cont : ContinuousWithinAt G (Ici (0 : ℝ)) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => exp (-t ^ 2 - 2 * t * x)) 0 := by fun_prop
    have h2 : ContinuousWithinAt (fun t : ℝ => t ^ (-lam)) (Ici (0 : ℝ)) 0 :=
      (continuous_rpow_const (by linarith : 0 ≤ -lam)).continuousAt.continuousWithinAt
    exact h1.continuousWithinAt.mul h2
  have hG_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (G' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 - 2 * s * x) (-2 * t - 2 * x) t := by
      have ha : HasDerivAt (fun s : ℝ => -(s ^ 2)) (-(2 * t)) t := by
        have hpow := (hasDerivAt_pow 2 t).fun_neg
        simpa [pow_one] using hpow
      have hb : HasDerivAt (fun s : ℝ => 2 * s * x) (2 * x) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).mul_const x
      have hc := ha.sub hb
      rwa [show -(2 * t) - 2 * x = -2 * t - 2 * x by ring] at hc
    have h2 : HasDerivAt (fun s : ℝ => exp (-s ^ 2 - 2 * s * x))
        (exp (-t ^ 2 - 2 * t * x) * (-2 * t - 2 * x)) t := h1.exp
    have h3 : HasDerivAt (fun s : ℝ => s ^ (-lam)) ((-lam) * t ^ (-lam - 1)) t :=
      hasDerivAt_rpow_const (Or.inl ht.ne')
    have h4 := h2.mul h3
    rwa [show exp (-t ^ 2 - 2 * t * x) * (-2 * t - 2 * x) * t ^ (-lam) +
        exp (-t ^ 2 - 2 * t * x) * (-lam * t ^ (-lam - 1)) = G' t by dsimp only [G']; ring] at h4
  have hI0 : IntegrableOn (fun t : ℝ => exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_sub_mul_rpow x (-lam - 1) (by linarith)
  have hI1 : IntegrableOn (fun t : ℝ => exp (-t ^ 2 - 2 * t * x) * t ^ (-lam)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_sub_mul_rpow x (-lam) (by linarith)
  have hI2 : IntegrableOn (fun t : ℝ => exp (-t ^ 2 - 2 * t * x) * t ^ (-lam + 1)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_sub_mul_rpow x (-lam + 1) (by linarith)
  have hG'_eq : ∀ t ∈ Ioi (0 : ℝ),
      G' t = -2 * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam + 1)) -
        2 * x * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam)) +
        (-lam) * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1)) := by
    intro t ht
    have ht_pow : t * t ^ (-lam) = t ^ (-lam + 1) := by
      calc t * t ^ (-lam) = t ^ (1 : ℝ) * t ^ (-lam) := by rw [rpow_one]
        _ = t ^ (1 + -lam) := (rpow_add ht 1 (-lam)).symm
        _ = t ^ (-lam + 1) := by congr 1; ring
    dsimp only [G']
    calc (-2 * t - 2 * x) * exp (-t ^ 2 - 2 * t * x) * t ^ (-lam) +
          -lam * exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1)
        = -2 * (exp (-t ^ 2 - 2 * t * x) * (t * t ^ (-lam))) -
          2 * x * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam)) +
          -lam * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1)) := by ring
      _ = _ := by rw [ht_pow]
  have hJ2 : IntegrableOn (fun t : ℝ => -2 * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam + 1))) (Ioi (0 : ℝ)) :=
    hI2.const_mul (-2)
  have hJ1 : IntegrableOn (fun t : ℝ => 2 * x * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam))) (Ioi (0 : ℝ)) :=
    hI1.const_mul (2 * x)
  have hJ0 : IntegrableOn (fun t : ℝ => (-lam) * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1))) (Ioi (0 : ℝ)) :=
    hI0.const_mul (-lam)
  have hJ21 : IntegrableOn
      (fun t : ℝ => -2 * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam + 1)) -
        2 * x * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam))) (Ioi (0 : ℝ)) := hJ2.sub hJ1
  have hJ : IntegrableOn
      (fun t : ℝ => -2 * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam + 1)) -
        2 * x * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam)) +
        (-lam) * (exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1))) (Ioi (0 : ℝ)) := hJ21.add hJ0
  have hG'_int : IntegrableOn G' (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun hJ (fun t ht => (hG'_eq t ht).symm) measurableSet_Ioi
  have hG_tendsto : Tendsto G atTop (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ => exp ((1 - 2 * x) ^ 2 / 4) * (exp (-t) * t ^ (-lam))) atTop (nhds 0) := by
      have hp := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (Nat.ceil (-lam))
      have hmul : Tendsto (fun t : ℝ => exp (-t) * t ^ (-lam)) atTop (nhds 0) := by
        refine squeeze_zero' ?_ ?_ hp
        · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
          exact mul_nonneg (exp_pos _).le (rpow_nonneg ht.le _)
        · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
          have hle : t ^ (-lam) ≤ t ^ (Nat.ceil (-lam) : ℕ) := by
            rw [← rpow_natCast]
            exact rpow_le_rpow_of_exponent_le ht (Nat.le_ceil (-lam))
          calc exp (-t) * t ^ (-lam) ≤ exp (-t) * t ^ (Nat.ceil (-lam) : ℕ) :=
                mul_le_mul_of_nonneg_left hle (exp_pos _).le
            _ = t ^ (Nat.ceil (-lam) : ℕ) * exp (-t) := mul_comm _ _
      simpa using hmul.const_mul (exp ((1 - 2 * x) ^ 2 / 4))
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (exp_pos _).le (rpow_nonneg ht.le _)
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
      have hexp : -t ^ 2 - 2 * t * x ≤ (1 - 2 * x) ^ 2 / 4 - t := by
        have hsq : 0 ≤ (t - (1 - 2 * x) / 2) ^ 2 := sq_nonneg _
        linarith
      calc G t = exp (-t ^ 2 - 2 * t * x) * t ^ (-lam) := rfl
        _ ≤ exp ((1 - 2 * x) ^ 2 / 4 - t) * t ^ (-lam) :=
            mul_le_mul_of_nonneg_right (exp_le_exp.mpr hexp) (rpow_nonneg ht.le _)
        _ = exp ((1 - 2 * x) ^ 2 / 4) * (exp (-t) * t ^ (-lam)) := by
            rw [sub_eq_add_neg, exp_add]; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv hG'_int hG_tendsto
  have hG0 : G 0 = 0 := by
    simp only [G, Real.zero_rpow (by linarith : -lam ≠ 0), mul_zero]
  rw [hG0, sub_zero] at hftc
  have hsplit : ∫ t in Ioi (0 : ℝ), G' t =
      -2 * (∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ (-lam + 1)) -
      2 * x * (∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ (-lam)) +
      (-lam) * (∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ (-lam - 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hG'_eq,
      integral_add hJ21 hJ0, integral_sub hJ2 hJ1,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hsplit] at hftc
  dsimp only [uInt]
  linarith

private lemma uInt_neg_deriv_tendsto_zero {lam : ℝ} (hlam : lam < 0) :
    Tendsto (deriv (fun x => uInt lam (-x))) atBot (nhds 0) := by
  have heq : deriv (fun x => uInt lam (-x)) =
      fun x => 2 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 + 2 * t * x) * t ^ (-lam) := by
    ext x
    have h1 : HasDerivAt (uInt lam ∘ Neg.neg)
        ((-2 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * (-x)) * t ^ (-lam)) * (-1)) x :=
      (uInt_deriv hlam (-x)).comp x (hasDerivAt_neg x)
    have h1d : deriv (fun t => uInt lam (-t)) x =
        (-2 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * (-x)) * t ^ (-lam)) * (-1) := h1.deriv
    rw [h1d]
    have harg : (fun t : ℝ => exp (-t ^ 2 - 2 * t * (-x)) * t ^ (-lam)) =
        fun t => exp (-t ^ 2 + 2 * t * x) * t ^ (-lam) := by
      ext t; congr 2; ring
    rw [harg]; ring
  rw [heq]
  have hint_zero : Tendsto (fun x : ℝ => ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 + 2 * t * x) * t ^ (-lam))
      atBot (nhds 0) := by
    have hbound_int : IntegrableOn (fun t : ℝ => exp (-t ^ 2) * t ^ (-lam)) (Ioi (0 : ℝ)) := by
      have h := integrableOn_exp_sq_mul_rpow 0 (-lam) (by linarith)
      simpa using h
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (F := fun x t => exp (-t ^ 2 + 2 * t * x) * t ^ (-lam))
      (f := fun _ => (0 : ℝ))
      (bound := fun t : ℝ => exp (-t ^ 2) * t ^ (-lam))
      (Eventually.of_forall fun x => by
        have h := aestronglyMeasurable_exp_rpow (2 * x) (-lam)
        have heq' : (fun t : ℝ => exp (-t ^ 2 + 2 * t * x) * t ^ (-lam)) =
            fun t => exp (-t ^ 2 + (2 * x) * t) * t ^ (-lam) := by
          ext t; congr 2; ring
        rw [heq']; exact h)
      (by
        filter_upwards [Iic_mem_atBot (0 : ℝ)] with x hx
        have hx' : x ≤ 0 := hx
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg ht'.le _))]
        have htx : 2 * t * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx'
        exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (rpow_nonneg ht'.le _))
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        have h1 : Tendsto (fun x : ℝ => -t ^ 2 + 2 * t * x) atBot atBot :=
          tendsto_const_nhds.add_atBot (Tendsto.const_mul_atBot (by positivity : 0 < 2 * t) tendsto_id)
        have h2 : Tendsto (fun x : ℝ => exp (-t ^ 2 + 2 * t * x)) atBot (nhds 0) :=
          Real.tendsto_exp_atBot.comp h1
        simpa using h2.mul_const (t ^ (-lam)))
    simpa using hlim
  simpa using hint_zero.const_mul 2

private lemma uInt_deriv_tendsto_atBot {lam : ℝ} (hlam : lam < 0) :
    Tendsto (fun x => |deriv (uInt lam) x|) atBot atTop := by
  have heq : ∀ x : ℝ, |deriv (uInt lam) x| =
      2 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ (-lam) := by
    intro x
    rw [(uInt_deriv hlam x).deriv, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    exact abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (exp_pos _).le (rpow_nonneg ht.le _))
  simp_rw [heq]
  have hlower : Tendsto (fun x : ℝ => 2 * exp (-4 - 2 * x)) atBot atTop := by
    have h1 : Tendsto (fun x : ℝ => -4 - 2 * x) atBot atTop := by
      have hneg : Tendsto (fun x : ℝ => -2 * x) atBot atTop :=
        Tendsto.const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
      have hadd := (tendsto_const_nhds (x := (-4 : ℝ))).add_atTop hneg
      simpa [sub_eq_add_neg, neg_mul] using hadd
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (Real.tendsto_exp_atTop.comp h1)
  refine tendsto_atTop_mono' atBot ?_ hlower
  filter_upwards [Iic_mem_atBot (0 : ℝ)] with x hx
  have hx' : x ≤ 0 := hx
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hI : IntegrableOn (fun t : ℝ => exp (-t ^ 2 - 2 * t * x) * t ^ (-lam)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_sub_mul_rpow x (-lam) (by linarith)
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun t ht => by
    have ht1 : 1 < t := ht.1
    show (0 : ℝ) < t
    linarith
  have h1 : ∫ t in Ioc (1 : ℝ) 2, exp (-4 - 2 * x) ≤
      ∫ t in Ioc (1 : ℝ) 2, exp (-t ^ 2 - 2 * t * x) * t ^ (-lam) := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) (hI.mono_set hsub) measurableSet_Ioc
    intro t ht
    have ht1 : 1 ≤ t := le_of_lt ht.1
    have ht2 : t ≤ 2 := ht.2
    have hsq : t ^ 2 ≤ 4 := by nlinarith
    have htx : -2 * x ≤ -2 * t * x := by nlinarith
    have hexp : exp (-4 - 2 * x) ≤ exp (-t ^ 2 - 2 * t * x) := exp_le_exp.mpr (by linarith)
    have hpow : (1 : ℝ) ≤ t ^ (-lam) := one_le_rpow ht1 (by linarith)
    calc exp (-4 - 2 * x) = exp (-4 - 2 * x) * 1 := (mul_one _).symm
      _ ≤ exp (-t ^ 2 - 2 * t * x) * t ^ (-lam) :=
          mul_le_mul hexp hpow (by norm_num) (exp_pos _).le
  have h2 : ∫ t in Ioc (1 : ℝ) 2, exp (-t ^ 2 - 2 * t * x) * t ^ (-lam) ≤
      ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * x) * t ^ (-lam) := by
    apply setIntegral_mono_set hI
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (exp_pos _).le (rpow_nonneg ht.le _)
    · exact Eventually.of_forall hsub
  have hconst : ∫ t in Ioc (1 : ℝ) 2, exp (-4 - 2 * x) = exp (-4 - 2 * x) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc]
    norm_num
  linarith

private lemma uInt_neg_ode {lam : ℝ} (hlam : lam < 0) (x : ℝ) :
    deriv (deriv (fun t => uInt lam (-t))) x - 2 * x * deriv (fun t => uInt lam (-t)) x +
      2 * lam * uInt lam (-x) = 0 := by
  have hd1 : ∀ y : ℝ, deriv (fun t => uInt lam (-t)) y = -deriv (uInt lam) (-y) := by
    intro y
    have h1 := (uInt_deriv hlam (-y)).comp y (hasDerivAt_neg y)
    have h1d : deriv (fun t => uInt lam (-t)) y =
        (-2 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * (-y)) * t ^ (-lam)) * (-1) := h1.deriv
    rw [h1d, (uInt_deriv hlam (-y)).deriv]
    ring
  have hd2 : deriv (deriv (fun t => uInt lam (-t))) x = deriv (deriv (uInt lam)) (-x) := by
    have heq : deriv (fun t => uInt lam (-t)) = fun y => -deriv (uInt lam) (-y) := funext hd1
    rw [heq]
    have h2 := ((uInt_deriv2 hlam (-x)).comp x (hasDerivAt_neg x)).neg
    have h2d : deriv (fun y => -deriv (uInt lam) (-y)) x =
        -((4 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * (-x)) * t ^ (-lam + 1)) * (-1)) := h2.deriv
    rw [h2d, (uInt_deriv2 hlam (-x)).deriv]
    ring
  rw [hd2, hd1 x]
  have hode := uInt_ode hlam (-x)
  linarith

private lemma main_proof (lam a₁ a₂ : ℝ) (hlam : lam < 0) (hni : ∀ n : ℤ, lam ≠ n) :
    let y : ℝ → ℝ := fun x => a₁ * kummerM (-lam / 2) (1 / 2) (x ^ 2) + a₂ * hermiteH lam x
    (∀ x : ℝ, deriv (deriv y) x - 2 * x * deriv y x + 2 * lam * y x = 0) ∧
    (Filter.Tendsto (deriv y) Filter.atBot (nhds 0) ↔
      a₂ * Real.Gamma (-lam / 2) * Real.Gamma (lam + 1) * Real.sin (Real.pi * lam) =
        Real.pi * a₁) := by
  intro y
  have hgl : 0 < Gamma (-lam) := Gamma_pos_of_pos (by linarith)
  have hg1 : 0 < Gamma (-lam / 2) := Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Gamma ((1 - lam) / 2) := Gamma_pos_of_pos (by linarith)
  have h2pos : 0 < (2 : ℝ) ^ (lam + 1) := rpow_pos_of_pos (by norm_num) _
  have hsqpi : 0 < √π := sqrt_pos.mpr pi_pos
  let c : ℝ := Gamma ((1 - lam) / 2) / ((2 : ℝ) ^ (lam + 1) * √π)
  have hc_pos : 0 < c := by positivity
  have hM_eq : ∀ x : ℝ,
      kummerM (-lam / 2) (1 / 2) (x ^ 2) = c * (hermiteH lam x + hermiteH lam (-x)) := by
    intro x
    have hsum : hermiteH lam x + hermiteH lam (-x) =
        (2 : ℝ) ^ (lam + 1) * √π / Gamma ((1 - lam) / 2) * kummerM (-lam / 2) (1 / 2) (x ^ 2) := by
      simp only [hermiteH, neg_sq]
      have h2pow : (2 : ℝ) ^ (lam + 1) = (2 : ℝ) ^ lam * 2 := by
        rw [rpow_add (by norm_num : (0 : ℝ) < 2), rpow_one]
      rw [h2pow]
      ring
    rw [hsum]
    dsimp only [c]
    field_simp [hg2.ne', h2pos.ne', hsqpi.ne']
  let p : ℝ := (a₂ + a₁ * c) / Gamma (-lam)
  let q : ℝ := (a₁ * c) / Gamma (-lam)
  have hy_eq : y = fun x => p * uInt lam x + q * uInt lam (-x) := by
    ext x
    dsimp only [y, p, q]
    rw [hM_eq x, uInt_eq_gamma_mul_hermiteH hlam x, uInt_eq_gamma_mul_hermiteH hlam (-x)]
    field_simp [hgl.ne']
    ring
  have hdu_diff : ∀ x : ℝ, DifferentiableAt ℝ (uInt lam) x := fun x =>
    (uInt_deriv hlam x).differentiableAt
  have hdu_neg_diff : ∀ x : ℝ, DifferentiableAt ℝ (fun t => uInt lam (-t)) x := fun x =>
    ((uInt_deriv hlam (-x)).comp x (hasDerivAt_neg x)).differentiableAt
  have hdu2_diff : ∀ x : ℝ, DifferentiableAt ℝ (deriv (uInt lam)) x := fun x =>
    (uInt_deriv2 hlam x).differentiableAt
  have hdu2_neg_diff : ∀ x : ℝ, DifferentiableAt ℝ (deriv (fun t => uInt lam (-t))) x := by
    intro x
    have heq : deriv (fun t => uInt lam (-t)) = fun z => -deriv (uInt lam) (-z) := by
      ext z
      have h1 := (uInt_deriv hlam (-z)).comp z (hasDerivAt_neg z)
      have h1d : deriv (fun t => uInt lam (-t)) z =
          (-2 * ∫ t in Ioi (0 : ℝ), exp (-t ^ 2 - 2 * t * (-z)) * t ^ (-lam)) * (-1) := h1.deriv
      rw [h1d, (uInt_deriv hlam (-z)).deriv]; ring
    rw [heq]
    exact (((uInt_deriv2 hlam (-x)).comp x (hasDerivAt_neg x)).neg).differentiableAt
  have hdy : ∀ x : ℝ, deriv y x = p * deriv (uInt lam) x + q * deriv (fun t => uInt lam (-t)) x := by
    intro x
    rw [hy_eq]
    have h1 := ((hdu_diff x).hasDerivAt.const_mul p).add ((hdu_neg_diff x).hasDerivAt.const_mul q)
    exact h1.deriv
  have hddy : ∀ x : ℝ,
      deriv (deriv y) x =
        p * deriv (deriv (uInt lam)) x + q * deriv (deriv (fun t => uInt lam (-t))) x := by
    intro x
    have heq : deriv y = fun z => p * deriv (uInt lam) z + q * deriv (fun t => uInt lam (-t)) z :=
      funext hdy
    rw [heq]
    have h1 := ((hdu2_diff x).hasDerivAt.const_mul p).add ((hdu2_neg_diff x).hasDerivAt.const_mul q)
    exact h1.deriv
  constructor
  · intro x
    rw [hddy x, hdy x]
    have hyx : y x = p * uInt lam x + q * uInt lam (-x) := congrFun hy_eq x
    rw [hyx]
    have h1 := uInt_ode hlam x
    have h2 := uInt_neg_ode hlam x
    linarith [mul_eq_zero_of_right p h1, mul_eq_zero_of_right q h2]
  · have hcoeff_iff : p = 0 ↔
        a₂ * Gamma (-lam / 2) * Gamma (lam + 1) * sin (π * lam) = π * a₁ := by
      have hsin_ne : sin (π * lam) ≠ 0 := by
        intro h0
        rw [Real.sin_eq_zero_iff] at h0
        obtain ⟨k, hk⟩ := h0
        have hlk : lam = k := mul_left_cancel₀ pi_ne_zero (by linarith : π * lam = π * (k : ℝ))
        exact hni k hlk
      have hrefl := Real.Gamma_mul_Gamma_one_sub (-lam)
      have hrefl1 : 1 - -lam = lam + 1 := by ring
      have hrefl2 : sin (π * -lam) = -sin (π * lam) := by rw [mul_neg, sin_neg]
      rw [hrefl1, hrefl2] at hrefl
      have hrefl_prod : Gamma (-lam) * Gamma (lam + 1) * sin (π * lam) = -π := by
        have h1 : Gamma (-lam) * Gamma (lam + 1) * (-sin (π * lam)) = π := by
          rw [hrefl, div_mul_cancel₀ _ (neg_ne_zero.mpr hsin_ne)]
        linarith
      have hdup := Real.Gamma_mul_Gamma_add_half (-lam / 2)
      have hdup1 : -lam / 2 + 1 / 2 = (1 - lam) / 2 := by ring
      have hdup2 : 2 * (-lam / 2) = -lam := by ring
      rw [hdup1, hdup2] at hdup
      have hdup3 : 1 - -lam = lam + 1 := by ring
      rw [hdup3] at hdup
      have hrel : Gamma (-lam / 2) * Gamma (lam + 1) * sin (π * lam) = -π / c := by
        dsimp only [c]
        rw [div_div_eq_mul_div, eq_div_iff hg2.ne']
        calc Gamma (-lam / 2) * Gamma (lam + 1) * sin (π * lam) * Gamma ((1 - lam) / 2)
            = (Gamma (-lam / 2) * Gamma ((1 - lam) / 2)) * Gamma (lam + 1) * sin (π * lam) := by ring
          _ = (Gamma (-lam) * (2 : ℝ) ^ (lam + 1) * √π) * Gamma (lam + 1) * sin (π * lam) := by
              rw [hdup]
          _ = (Gamma (-lam) * Gamma (lam + 1) * sin (π * lam)) * ((2 : ℝ) ^ (lam + 1) * √π) := by ring
          _ = -π * ((2 : ℝ) ^ (lam + 1) * √π) := by rw [hrefl_prod]
      have hp0 : p = 0 ↔ a₂ + a₁ * c = 0 := by
        dsimp only [p]
        exact div_eq_zero_iff.trans (or_iff_left hgl.ne')
      rw [hp0]
      constructor
      · intro h0
        calc a₂ * Gamma (-lam / 2) * Gamma (lam + 1) * sin (π * lam)
            = a₂ * (Gamma (-lam / 2) * Gamma (lam + 1) * sin (π * lam)) := by ring
          _ = a₂ * (-π / c) := by rw [hrel]
          _ = (-a₁ * c) * (-π / c) := by rw [show a₂ = -a₁ * c by linarith]
          _ = π * a₁ := by field_simp [hc_pos.ne']
      · intro h0
        have h1 : a₂ * (-π / c) = π * a₁ := by
          rw [← hrel]
          linarith
        have h2 := congrArg (· * c) h1
        field_simp [hc_pos.ne', pi_ne_zero] at h2
        linarith
    rw [← hcoeff_iff]
    constructor
    · intro htend
      by_contra hp_ne
      have hq_zero : Tendsto (fun x => q * deriv (fun t => uInt lam (-t)) x) atBot (nhds 0) := by
        simpa using (uInt_neg_deriv_tendsto_zero hlam).const_mul q
      have hp_zero : Tendsto (fun x => p * deriv (uInt lam) x) atBot (nhds 0) := by
        have hsub := htend.sub hq_zero
        have heq : (fun x => deriv y x - q * deriv (fun t => uInt lam (-t)) x) =
            fun x => p * deriv (uInt lam) x := by
          ext x; rw [hdy x]; ring
        rw [heq, sub_zero] at hsub
        exact hsub
      have habs_zero : Tendsto (fun x => |p * deriv (uInt lam) x|) atBot (nhds 0) := by
        have h1 := continuous_abs.continuousAt.tendsto.comp hp_zero
        simpa only [Function.comp_def, abs_zero] using h1
      have habs_top : Tendsto (fun x => |p * deriv (uInt lam) x|) atBot atTop := by
        have heq : (fun x => |p * deriv (uInt lam) x|) = fun x => |p| * |deriv (uInt lam) x| := by
          ext x; exact abs_mul p _
        rw [heq]
        exact Tendsto.const_mul_atTop (abs_pos.mpr hp_ne) (uInt_deriv_tendsto_atBot hlam)
      exact not_tendsto_atTop_of_tendsto_nhds habs_zero habs_top
    · intro hp0
      have heq : deriv y = fun x => q * deriv (fun t => uInt lam (-t)) x := by
        ext x; rw [hdy x, hp0, zero_mul, zero_add]
      rw [heq]
      simpa using (uInt_neg_deriv_tendsto_zero hlam).const_mul q

end OMA.S_mo_326165.Proof

theorem OMA.solution : type_of% @OMA.S_mo_326165.main :=
  fun lam a₁ a₂ hlam hni => OMA.S_mo_326165.Proof.main_proof lam a₁ a₂ hlam hni
