import OMAStatements.S_mo_364141_c2
import Mathlib

open Set Filter Topology MeasureTheory
open OMA.S_mo_364141_c2

namespace MO364141

macro "fsr" : tactic => `(tactic| first | (field_simp; ring) | field_simp | ring)

noncomputable def e0 (t : ℝ) (n : ℕ) : ℝ := t ^ n / ((n.factorial : ℝ) * (n.factorial : ℝ))
noncomputable def e1 (t : ℝ) (n : ℕ) : ℝ := t ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))
noncomputable def P0 (t : ℝ) : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n * e0 t n
noncomputable def P1 (t : ℝ) : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n * e1 t n

lemma fac_ge (n : ℕ) : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n

lemma fac_succ (n : ℕ) : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

lemma fac_mono (n : ℕ) : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
  exact_mod_cast Nat.factorial_le (Nat.le_succ n)

lemma summ_gen (t : ℝ) (d : ℕ → ℝ) (hd : ∀ n : ℕ, (n.factorial : ℝ) ≤ d n) :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n * (t ^ n / d n)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => |t| ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial _) (fun n => ?_)
  have h1 := fac_ge n
  have h2 := hd n
  have h3 : 0 < d n := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_pow,
    abs_of_pos h3, div_le_div_iff₀ h3 (by linarith)]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma sum0 (t : ℝ) : Summable (fun n : ℕ => (-1 : ℝ) ^ n * e0 t n) :=
  summ_gen t (fun n : ℕ => (n.factorial : ℝ) * (n.factorial : ℝ))
    (fun n => le_mul_of_one_le_right (by positivity) (fac_ge n))

lemma sum1 (t : ℝ) : Summable (fun n : ℕ => (-1 : ℝ) ^ n * e1 t n) :=
  summ_gen t (fun n : ℕ => (n.factorial : ℝ) * ((n + 1).factorial : ℝ))
    (fun n => le_mul_of_one_le_right (by positivity) (fac_ge (n + 1)))

lemma anti_gen (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (hm : ∀ n, d n ≤ d (n + 1)) : Antitone (fun n : ℕ => t ^ n / d n) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  have h2 : t ^ (n + 1) ≤ t ^ n := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg h0 n) h1
  show t ^ (n + 1) / d (n + 1) ≤ t ^ n / d n
  rw [div_le_div_iff₀ (hd (n + 1)) (hd n)]
  calc t ^ (n + 1) * d n ≤ t ^ n * d n := mul_le_mul_of_nonneg_right h2 (hd n).le
    _ ≤ t ^ n * d (n + 1) := mul_le_mul_of_nonneg_left (hm n) (pow_nonneg h0 n)

lemma anti0 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Antitone (e0 t) :=
  anti_gen t h0 h1 (fun n : ℕ => (n.factorial : ℝ) * (n.factorial : ℝ)) (fun n => by positivity)
    (fun n => mul_le_mul (fac_mono n) (fac_mono n) (by positivity) (by positivity))

lemma anti1 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Antitone (e1 t) :=
  anti_gen t h0 h1 (fun n : ℕ => (n.factorial : ℝ) * ((n + 1).factorial : ℝ))
    (fun n => by positivity)
    (fun n => mul_le_mul (fac_mono n) (fac_mono (n + 1)) (by positivity) (by positivity))

lemma alt_bounds (f : ℕ → ℝ) (hf : Antitone f) (hs : Summable (fun i : ℕ => (-1 : ℝ) ^ i * f i))
    (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * f i ≤ ∑' i : ℕ, (-1 : ℝ) ^ i * f i ∧
    ∑' i : ℕ, (-1 : ℝ) ^ i * f i ≤ ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ i * f i :=
  ⟨hf.alternating_series_le_tendsto hs.hasSum.tendsto_sum_nat k,
   hf.tendsto_le_alternating_series hs.hasSum.tendsto_sum_nat k⟩

lemma P0_bounds (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * e0 t i ≤ P0 t ∧
    P0 t ≤ ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ i * e0 t i :=
  alt_bounds (e0 t) (anti0 t h0 h1) (sum0 t) k

lemma P1_bounds (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * e1 t i ≤ P1 t ∧
    P1 t ≤ ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ i * e1 t i :=
  alt_bounds (e1 t) (anti1 t h0 h1) (sum1 t) k

lemma P_bounds (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 - t ≤ P0 t ∧ P0 t ≤ 1 ∧ 1 / 2 ≤ P1 t ∧ P1 t ≤ 1 := by
  have a1 := (P0_bounds t h0 h1 1).1
  have a2 := (P0_bounds t h0 h1 0).2
  have a3 := (P1_bounds t h0 h1 1).1
  have a4 := (P1_bounds t h0 h1 0).2
  norm_num [Finset.sum_range_succ, e0, e1, Nat.factorial] at a1 a2 a3 a4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- termwise differentiation of a power series with factorially small coefficients -/
lemma PS1 (a : ℕ → ℝ) (ha : ∀ n : ℕ, |a n| * ((n : ℝ) + 1) ≤ 1 / (n.factorial : ℝ)) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, a n * x ^ (n + 1))
      (∑' n : ℕ, a n * (((n : ℝ) + 1) * x ^ n)) x := by
  have hR : (0 : ℝ) < |x| + 1 := by positivity
  refine hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => (|x| + 1) ^ n / (n.factorial : ℝ))
    (g := fun (n : ℕ) (z : ℝ) => a n * z ^ (n + 1))
    (g' := fun (n : ℕ) (z : ℝ) => a n * (((n : ℝ) + 1) * z ^ n))
    (t := Metric.ball 0 (|x| + 1)) (y₀ := 0)
    (Real.summable_pow_div_factorial _) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n y _ => ?_) (fun n y hy => ?_) (Metric.mem_ball_self hR) ?_ ?_
  · simpa using (hasDerivAt_pow (n + 1) y).const_mul (a n)
  · have hy' : |y| ≤ |x| + 1 := by
      have := Metric.mem_ball.1 hy
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    have h3 := ha n
    have h4 : |y| ^ n ≤ (|x| + 1) ^ n := pow_le_pow_left₀ (abs_nonneg y) hy' n
    show ‖a n * (((n : ℝ) + 1) * y ^ n)‖ ≤ (|x| + 1) ^ n / (n.factorial : ℝ)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    calc |a n| * (((n : ℝ) + 1) * |y| ^ n) = (|a n| * ((n : ℝ) + 1)) * |y| ^ n := by ring
      _ ≤ (1 / (n.factorial : ℝ)) * (|x| + 1) ^ n :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = (|x| + 1) ^ n / (n.factorial : ℝ) := by ring
  · simp
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith

lemma hb_gen (n m : ℕ) (d : ℝ) (hd : ((n : ℝ) + 1) * (n.factorial : ℝ) ≤ d) :
    |(-1 : ℝ) ^ m / d| * ((n : ℝ) + 1) ≤ 1 / (n.factorial : ℝ) := by
  have hf := fac_ge n
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) * (n.factorial : ℝ) := by positivity
  have hd0 : 0 < d := lt_of_lt_of_le hpos hd
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hd0, div_mul_eq_mul_div, one_mul,
    div_le_div_iff₀ hd0 (by linarith)]
  linarith

lemma hasDeriv_tP1 (t : ℝ) : HasDerivAt (fun t : ℝ => t * P1 t) (P0 t) t := by
  have hb : ∀ n : ℕ, |(-1 : ℝ) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))| *
      ((n : ℝ) + 1) ≤ 1 / (n.factorial : ℝ) := fun n => hb_gen n n _ (by
        rw [fac_succ]; exact le_mul_of_one_le_left (by positivity) (fac_ge n))
  have h := PS1 _ hb t
  have q1 : (fun t : ℝ => t * P1 t) = fun t : ℝ => ∑' n : ℕ,
      (-1 : ℝ) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) * t ^ (n + 1) := by
    funext s
    rw [P1, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    rw [e1]; ring
  have q2 : P0 t = ∑' n : ℕ, (-1 : ℝ) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
      (((n : ℝ) + 1) * t ^ n) := by
    rw [P0]
    refine tsum_congr (fun n => ?_)
    rw [e0, fac_succ]
    have := fac_ge n
    fsr
  rw [q1, q2]; exact h

lemma hasDeriv_P0 (t : ℝ) : HasDerivAt P0 (-P1 t) t := by
  have hb : ∀ n : ℕ, |(-1 : ℝ) ^ (n + 1) / (((n + 1).factorial : ℝ) * ((n + 1).factorial : ℝ))| *
      ((n : ℝ) + 1) ≤ 1 / (n.factorial : ℝ) := fun n => hb_gen n (n + 1) _ (by
        rw [← fac_succ]; exact le_mul_of_one_le_right (by positivity) (fac_ge (n + 1)))
  have h := ((hasDerivAt_const t (1 : ℝ)).add (PS1 _ hb t)).congr_deriv (zero_add _)
  have q1 : P0 = fun t : ℝ => 1 + ∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) / (((n + 1).factorial : ℝ) * ((n + 1).factorial : ℝ)) * t ^ (n + 1) := by
    funext s
    rw [P0, (sum0 s).tsum_eq_zero_add]
    congr 1
    · simp [e0]
    · refine tsum_congr (fun n => ?_)
      rw [e0]; ring
  have q2 : -P1 t = ∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) / (((n + 1).factorial : ℝ) * ((n + 1).factorial : ℝ)) *
      (((n : ℝ) + 1) * t ^ n) := by
    rw [P1, ← tsum_neg]
    refine tsum_congr (fun n => ?_)
    rw [e1, fac_succ, pow_succ]
    have := fac_ge n
    fsr
  rw [q1, q2]; exact h

lemma cont_P1 : Continuous P1 := by
  have hb : ∀ n : ℕ, |(-1 : ℝ) ^ (n + 1) /
      (((n + 1).factorial : ℝ) * ((n + 1 + 1).factorial : ℝ))| *
      ((n : ℝ) + 1) ≤ 1 / (n.factorial : ℝ) := fun n => hb_gen n (n + 1) _ (by
        rw [← fac_succ]; exact le_mul_of_one_le_right (by positivity) (fac_ge (n + 1 + 1)))
  have q1 : P1 = fun t : ℝ => 1 + ∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) / (((n + 1).factorial : ℝ) * ((n + 1 + 1).factorial : ℝ)) *
        t ^ (n + 1) := by
    funext s
    rw [P1, (sum1 s).tsum_eq_zero_add]
    congr 1
    · simp [e1]
    · refine tsum_congr (fun n => ?_)
      rw [e1]; ring
  rw [q1]
  exact continuous_iff_continuousAt.2
    (fun t => ((hasDerivAt_const t (1 : ℝ)).add (PS1 _ hb t)).continuousAt)

lemma cont_P0 : Continuous P0 :=
  continuous_iff_continuousAt.2 fun x => (hasDeriv_P0 x).continuousAt

lemma J0_eq (x : ℝ) : besselJ0 x = P0 (x ^ 2 / 4) := by
  rw [besselJ0, P0]
  refine tsum_congr (fun k => ?_)
  rw [e0, pow_mul, show (x / 2) ^ 2 = x ^ 2 / 4 by ring]; ring

lemma J1_eq (x : ℝ) : besselJ1 x = x / 2 * P1 (x ^ 2 / 4) := by
  rw [besselJ1, P1, ← tsum_mul_left]
  refine tsum_congr (fun k => ?_)
  rw [e1, pow_succ, pow_mul, show (x / 2) ^ 2 = x ^ 2 / 4 by ring]; ring

lemma hq (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (2 * x / 4) x := by
  simpa using (hasDerivAt_pow 2 x).div_const 4

lemma hasDeriv_J0 (x : ℝ) : HasDerivAt besselJ0 (-besselJ1 x) x := by
  have h := (hasDeriv_P0 (x ^ 2 / 4)).comp x (hq x)
  have e : besselJ0 = P0 ∘ (fun x : ℝ => x ^ 2 / 4) := funext J0_eq
  rw [e, J1_eq]
  exact h.congr_deriv (by ring)

lemma hasDeriv_xJ1 (x : ℝ) : HasDerivAt (fun x : ℝ => x * besselJ1 x) (x * besselJ0 x) x := by
  have h := ((hasDeriv_tP1 (x ^ 2 / 4)).comp x (hq x)).const_mul 2
  have e : (fun x : ℝ => x * besselJ1 x) =
      fun x : ℝ => 2 * (((fun t : ℝ => t * P1 t) ∘ (fun x : ℝ => x ^ 2 / 4)) x) := by
    funext y; rw [J1_eq]; simp only [Function.comp]; ring
  rw [e, J0_eq]
  exact h.congr_deriv (by ring)

lemma cont_J0 : Continuous besselJ0 :=
  continuous_iff_continuousAt.2 fun x => (hasDeriv_J0 x).continuousAt

lemma cont_J1 : Continuous besselJ1 := by
  have e : besselJ1 = fun x : ℝ => x / 2 * P1 (x ^ 2 / 4) := funext J1_eq
  rw [e]
  exact (continuous_id.div_const 2).mul (cont_P1.comp ((continuous_pow 2).div_const 4))

lemma J_bounds (y : ℝ) (h0 : 0 ≤ y) (h2 : y ≤ 2) :
    y / 4 ≤ besselJ1 y ∧ 1 - y ^ 2 / 4 ≤ besselJ0 y ∧ besselJ0 y ≤ 1 := by
  have ht0 : 0 ≤ y ^ 2 / 4 := by positivity
  have ht1 : y ^ 2 / 4 ≤ 1 := by nlinarith
  obtain ⟨b1, b2, b3, b4⟩ := P_bounds (y ^ 2 / 4) ht0 ht1
  rw [J1_eq, J0_eq]
  refine ⟨?_, b1, b2⟩
  nlinarith [mul_nonneg h0 (sub_nonneg.2 b3)]

noncomputable def gam (t : ℝ) : ℝ := 2 * (t * P1 t) - 4 * P0 t

lemma g_eq (x : ℝ) : x * besselJ1 x - 4 * besselJ0 x = gam (x ^ 2 / 4) := by
  rw [J1_eq, J0_eq, gam]; ring

lemma hasDeriv_gam (t : ℝ) : HasDerivAt gam (2 * P0 t + 4 * P1 t) t := by
  have h := ((hasDeriv_tP1 t).const_mul 2).sub ((hasDeriv_P0 t).const_mul 4)
  exact h.congr_deriv (by ring)

lemma cont_gam : Continuous gam :=
  continuous_iff_continuousAt.2 fun x => (hasDeriv_gam x).continuousAt

lemma mono_gam : StrictMonoOn gam (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) cont_gam.continuousOn (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(hasDeriv_gam x).deriv]
  obtain ⟨b1, b2, b3, b4⟩ := P_bounds x hx.1.le hx.2.le
  linarith [hx.2]

noncomputable def ta : ℝ := 910191168211473 / 10 ^ 15
noncomputable def tb : ℝ := 9101911682114745 / 10 ^ 16

lemma num_a : 2 * ta * (∑ i ∈ Finset.range 13, (-1 : ℝ) ^ i * e1 ta i) -
    4 * (∑ i ∈ Finset.range 12, (-1 : ℝ) ^ i * e0 ta i) ≤ 0 := by
  norm_num [Finset.sum_range_succ, e0, e1, ta, Nat.factorial]

lemma num_b : 0 ≤ 2 * tb * (∑ i ∈ Finset.range 12, (-1 : ℝ) ^ i * e1 tb i) -
    4 * (∑ i ∈ Finset.range 13, (-1 : ℝ) ^ i * e0 tb i) := by
  norm_num [Finset.sum_range_succ, e0, e1, tb, Nat.factorial]

lemma exists_tau : ∃ τ : ℝ, ta ≤ τ ∧ τ ≤ tb ∧ gam τ = 0 := by
  have ha0 : (0 : ℝ) ≤ ta := by norm_num [ta]
  have ha1 : ta ≤ 1 := by norm_num [ta]
  have hb0 : (0 : ℝ) ≤ tb := by norm_num [tb]
  have hb1 : tb ≤ 1 := by norm_num [tb]
  have hab : ta ≤ tb := by norm_num [ta, tb]
  have hA1 : ∑ i ∈ Finset.range 12, (-1 : ℝ) ^ i * e0 ta i ≤ P0 ta := (P0_bounds ta ha0 ha1 6).1
  have hA2 : P1 ta ≤ ∑ i ∈ Finset.range 13, (-1 : ℝ) ^ i * e1 ta i := (P1_bounds ta ha0 ha1 6).2
  have hB1 : P0 tb ≤ ∑ i ∈ Finset.range 13, (-1 : ℝ) ^ i * e0 tb i := (P0_bounds tb hb0 hb1 6).2
  have hB2 : ∑ i ∈ Finset.range 12, (-1 : ℝ) ^ i * e1 tb i ≤ P1 tb := (P1_bounds tb hb0 hb1 6).1
  have hga : gam ta ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hA2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha0)
    have h2 := num_a
    rw [gam]; linarith
  have hgb : 0 ≤ gam tb := by
    have h1 := mul_le_mul_of_nonneg_left hB2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb0)
    have h2 := num_b
    rw [gam]; linarith
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc hab cont_gam.continuousOn ⟨hga, hgb⟩
  exact ⟨τ, hτ.1, hτ.2, hτ0⟩

noncomputable def AA (y : ℝ) : ℝ := besselJ0 y / (y * besselJ1 y)
noncomputable def AA' (y : ℝ) : ℝ :=
  (-besselJ1 y * (y * besselJ1 y) - besselJ0 y * (y * besselJ0 y)) / (y * besselJ1 y) ^ 2

lemma hasDeriv_AA (y : ℝ) (hy : y * besselJ1 y ≠ 0) : HasDerivAt AA (AA' y) y :=
  (hasDeriv_J0 y).fun_div (hasDeriv_xJ1 y) hy

lemma AA_bound (y : ℝ) (h0 : 0 < y) (h2 : y ≤ 2) : |AA y| ≤ 4 / y ^ 2 := by
  obtain ⟨b1, b2, b3⟩ := J_bounds y h0.le h2
  have hj : 0 < besselJ1 y := by linarith
  have hJ0 : 0 ≤ besselJ0 y := by
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ 2 + y)]
  rw [AA, abs_of_nonneg (div_nonneg hJ0 (by positivity)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg h0.le (sub_nonneg.2 b1),
    mul_nonneg (mul_nonneg h0.le h0.le) (sub_nonneg.2 b3)]

lemma alg_id (x fx Fx lam j0 j1 : ℝ) (hx : x ≠ 0) (hj : j1 ≠ 0) (hl : lam ≠ 0) :
    (x * fx ^ 2 - lam ^ 2 * (Fx ^ 2 / x)) -
      ((x * fx * Fx + Fx * (x * fx)) * (lam ^ 2 * (j0 / (lam * x * j1))) +
        Fx * Fx * (lam ^ 2 *
          ((-j1 * (lam * x * j1) - j0 * (lam * x * j0)) / (lam * x * j1) ^ 2 * lam)))
      = x * (fx - Fx * lam * j0 / (x * j1)) ^ 2 := by
  field_simp
  ring

lemma cwa_zero (G b : ℝ → ℝ) (hb : Continuous b) (hb0 : b 0 = 0) (h0 : G 0 = 0)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, |G t| ≤ b t) : ContinuousWithinAt G (Icc 0 1) 0 := by
  have h1 : Tendsto b (𝓝[Icc 0 1] 0) (𝓝 0) := by
    have := hb.continuousWithinAt (s := Icc (0 : ℝ) 1) (x := 0)
    rwa [ContinuousWithinAt, hb0] at this
  have h2 : Tendsto G (𝓝[Icc 0 1] 0) (𝓝 0) :=
    squeeze_zero_norm' (eventually_nhdsWithin_of_forall (fun t ht => by
      rw [Real.norm_eq_abs]; exact hG t ht)) h1
  rw [ContinuousWithinAt, h0]; exact h2

lemma adm_core (lam : ℝ) (hl0 : 0 < lam) (hl2 : lam ≤ 2)
    (hroot : lam * besselJ1 lam = 4 * besselJ0 lam)
    (f F : ℝ → ℝ) (hf : Continuous f) (hF : ∀ ρ, HasDerivAt F (ρ * f ρ) ρ) (hF0 : F 0 = 0)
    (M : ℝ) (hFb : ∀ ρ ∈ Icc (0 : ℝ) 1, |F ρ| ≤ M * ρ ^ 2) :
    lam ^ 2 * (∫ ρ in (0 : ℝ)..1, F ρ ^ 2 / ρ) + lam ^ 2 / 4 * F 1 ^ 2
      ≤ ∫ r in (0 : ℝ)..1, r * f r ^ 2 := by
  have hl0' : lam ≠ 0 := hl0.ne'
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun ρ => (hF ρ).continuousAt
  have hFsq : ∀ t ∈ Icc (0 : ℝ) 1, F t ^ 2 ≤ M ^ 2 * t ^ 4 := by
    intro t ht
    calc F t ^ 2 = |F t| ^ 2 := (sq_abs _).symm
      _ ≤ (M * t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hFb t ht) 2
      _ = M ^ 2 * t ^ 4 := by ring
  have hG : ContinuousOn (fun ρ : ℝ => F ρ ^ 2 / ρ) (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst h
      refine cwa_zero _ (fun t => M ^ 2 * t ^ 3) (by fun_prop) (by simp) (by simp) (fun t ht => ?_)
      rcases ht.1.eq_or_lt with h' | h'
      · subst h'; simp
      · show |F t ^ 2 / t| ≤ M ^ 2 * t ^ 3
        rw [abs_div, abs_of_pos h', abs_of_nonneg (sq_nonneg _), div_le_iff₀ h']
        calc F t ^ 2 ≤ M ^ 2 * t ^ 4 := hFsq t ht
          _ = M ^ 2 * t ^ 3 * t := by ring
    · exact ((hFc.continuousAt.pow 2).div continuousAt_id (ne_of_gt h)).continuousWithinAt
  have hi2 : IntervalIntegrable (fun ρ : ℝ => F ρ ^ 2 / ρ) volume 0 1 :=
    hG.intervalIntegrable_of_Icc zero_le_one
  have hi1 : IntervalIntegrable (fun ρ : ℝ => ρ * f ρ ^ 2) volume 0 1 :=
    (continuous_id.mul (hf.pow 2)).intervalIntegrable _ _
  have hy : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → 0 < lam * ρ ∧ lam * ρ ≤ 2 := fun ρ h1 h2 =>
    ⟨mul_pos hl0 h1, by nlinarith [mul_le_mul_of_nonneg_left h2 hl0.le]⟩
  have hK : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → lam * ρ * besselJ1 (lam * ρ) ≠ 0 := by
    intro ρ h1 h2
    obtain ⟨y0, y2⟩ := hy ρ h1 h2
    have := (J_bounds (lam * ρ) y0.le y2).1
    have hj : 0 < besselJ1 (lam * ρ) := by linarith
    exact (mul_pos y0 hj).ne'
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun ρ => F ρ * F ρ * (lam ^ 2 * AA (lam * ρ)) := ⟨_, rfl⟩
  have hHd : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → HasDerivAt H
      ((ρ * f ρ * F ρ + F ρ * (ρ * f ρ)) * (lam ^ 2 * AA (lam * ρ)) +
        F ρ * F ρ * (lam ^ 2 * (AA' (lam * ρ) * lam))) ρ := by
    intro ρ h1 h2
    have hl : HasDerivAt (fun ρ : ℝ => lam * ρ) lam ρ := by
      simpa using (hasDerivAt_id' ρ).const_mul lam
    have hA := (hasDeriv_AA (lam * ρ) (hK ρ h1 h2)).comp ρ hl
    rw [hH]
    exact ((hF ρ).mul (hF ρ)).mul (hA.const_mul (lam ^ 2))
  have hH0 : H 0 = 0 := by simp [hH, hF0]
  have hHb : ∀ t ∈ Icc (0 : ℝ) 1, |H t| ≤ 4 * M ^ 2 * t ^ 2 := by
    intro t ht
    rcases ht.1.eq_or_lt with h' | h'
    · subst h'; rw [hH0]; simp
    · obtain ⟨y0, y2⟩ := hy t h' ht.2
      have hA := AA_bound (lam * t) y0 y2
      have h4 := hFsq t ht
      have ht0 : t ≠ 0 := h'.ne'
      have e : H t = F t ^ 2 * lam ^ 2 * AA (lam * t) := by rw [hH]; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ F t ^ 2 * lam ^ 2)]
      calc F t ^ 2 * lam ^ 2 * |AA (lam * t)|
          ≤ (M ^ 2 * t ^ 4) * lam ^ 2 * (4 / (lam * t) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h4 (sq_nonneg lam)) hA (abs_nonneg _)
              (by positivity)
        _ = 4 * M ^ 2 * t ^ 2 := by fsr
  have hHc : ContinuousOn H (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst h
      exact cwa_zero H (fun t => 4 * M ^ 2 * t ^ 2) (by fun_prop) (by simp) hH0 hHb
    · exact (hHd x h hx.2).continuousAt.continuousWithinAt
  have hφg : ∀ x ∈ Ioo (0 : ℝ) 1,
      (x * f x * F x + F x * (x * f x)) * (lam ^ 2 * AA (lam * x)) +
        F x * F x * (lam ^ 2 * (AA' (lam * x) * lam)) ≤ x * f x ^ 2 - lam ^ 2 * (F x ^ 2 / x) := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hK' := hK x hx.1 hx.2.le
    have hj : besselJ1 (lam * x) ≠ 0 := right_ne_zero_of_mul hK'
    have h := alg_id x (f x) (F x) lam (besselJ0 (lam * x)) (besselJ1 (lam * x)) hx0 hj hl0'
    have h2 : 0 ≤ x * (f x - F x * lam * besselJ0 (lam * x) / (x * besselJ1 (lam * x))) ^ 2 :=
      mul_nonneg hx.1.le (sq_nonneg _)
    simp only [AA, AA']
    linarith
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (a := 0) (b := 1) (g := H)
    (g' := fun ρ => (ρ * f ρ * F ρ + F ρ * (ρ * f ρ)) * (lam ^ 2 * AA (lam * ρ)) +
        F ρ * F ρ * (lam ^ 2 * (AA' (lam * ρ) * lam)))
    (φ := fun ρ => ρ * f ρ ^ 2 - lam ^ 2 * (F ρ ^ 2 / ρ))
    zero_le_one hHc (fun x hx => (hHd x hx.1 hx.2.le).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
      (hi1.sub (hi2.const_mul (lam ^ 2)))) hφg
  rw [intervalIntegral.integral_sub hi1 (hi2.const_mul (lam ^ 2)),
    intervalIntegral.integral_const_mul, hH0, sub_zero] at key
  have hH1 : H 1 = lam ^ 2 / 4 * F 1 ^ 2 := by
    have hj := (J_bounds lam hl0.le hl2).1
    have hj1 : 0 < besselJ1 lam := by linarith
    have hJ0 : besselJ0 lam ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hroot; exact (mul_pos hl0 hj1).ne' hroot
    rw [hH]
    simp only [AA, mul_one]
    rw [hroot]
    fsr
  rw [hH1] at key
  linarith

lemma adm_cont (lam : ℝ) (hl0 : 0 < lam) (hl2 : lam ≤ 2)
    (hroot : lam * besselJ1 lam = 4 * besselJ0 lam) (f : ℝ → ℝ) (hf : Continuous f) :
    4 * (∫ ρ in (0 : ℝ)..1, (∫ r in (0 : ℝ)..ρ, r * f r) ^ 2 / ρ) +
      (∫ r in (0 : ℝ)..1, r * f r) ^ 2 ≤ 4 / lam ^ 2 * ∫ r in (0 : ℝ)..1, r * f r ^ 2 := by
  have hcf : Continuous (fun r : ℝ => r * f r) := continuous_id.mul hf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc (0 : ℝ) 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hFb : ∀ ρ ∈ Icc (0 : ℝ) 1, |∫ r in (0 : ℝ)..ρ, r * f r| ≤ M * ρ ^ 2 := by
    intro ρ hρ
    have hb : ∀ x ∈ Set.uIoc (0 : ℝ) ρ, ‖x * f x‖ ≤ M * ρ := by
      intro x hx
      rw [uIoc_of_le hρ.1] at hx
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hx.1, mul_comm]
      exact mul_le_mul (hM x ⟨hx.1.le, hx.2.trans hρ.2⟩) hx.2 hx.1.le hM0
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_nonneg hρ.1, Real.norm_eq_abs] at this
    calc |∫ r in (0 : ℝ)..ρ, r * f r| ≤ M * ρ * ρ := this
      _ = M * ρ ^ 2 := by ring
  have key := adm_core lam hl0 hl2 hroot f (fun ρ => ∫ r in (0 : ℝ)..ρ, r * f r) hf
    (fun ρ => (hcf.integral_hasStrictDerivAt 0 ρ).hasDerivAt) (by simp) M hFb
  have hl : 0 < lam ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  nlinarith [key]

lemma adm (lam : ℝ) (hl0 : 0 < lam) (hl2 : lam ≤ 2)
    (hroot : lam * besselJ1 lam = 4 * besselJ0 lam) : Admissible (4 / lam ^ 2) := by
  intro f hf
  have hpc : Continuous (fun r : ℝ => ((projIcc (0 : ℝ) 1 zero_le_one r : Icc (0 : ℝ) 1) : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hftc : Continuous (fun r : ℝ => f (projIcc (0 : ℝ) 1 zero_le_one r)) :=
    hf.comp_continuous hpc (fun r => (projIcc (0 : ℝ) 1 zero_le_one r).2)
  have heq : ∀ r ∈ Icc (0 : ℝ) 1, f (projIcc (0 : ℝ) 1 zero_le_one r) = f r := fun r hr => by
    rw [projIcc_of_mem zero_le_one hr]
  have h := adm_cont lam hl0 hl2 hroot _ hftc
  have q1 : ∀ ρ ∈ Icc (0 : ℝ) 1, (∫ r in (0 : ℝ)..ρ, r * f (projIcc (0 : ℝ) 1 zero_le_one r)) =
      ∫ r in (0 : ℝ)..ρ, r * f r := fun ρ hρ =>
    intervalIntegral.integral_congr (fun r hr => by
      rw [uIcc_of_le hρ.1] at hr
      show r * f (projIcc (0 : ℝ) 1 zero_le_one r) = r * f r
      rw [heq r ⟨hr.1, hr.2.trans hρ.2⟩])
  have q2 : (∫ ρ in (0 : ℝ)..1, (∫ r in (0 : ℝ)..ρ, r * f (projIcc (0 : ℝ) 1 zero_le_one r)) ^ 2 / ρ)
      = ∫ ρ in (0 : ℝ)..1, (∫ r in (0 : ℝ)..ρ, r * f r) ^ 2 / ρ :=
    intervalIntegral.integral_congr (fun ρ hρ => by
      rw [uIcc_of_le zero_le_one] at hρ
      show (∫ r in (0 : ℝ)..ρ, r * f (projIcc (0 : ℝ) 1 zero_le_one r)) ^ 2 / ρ =
        (∫ r in (0 : ℝ)..ρ, r * f r) ^ 2 / ρ
      rw [q1 ρ hρ])
  have q3 : (∫ r in (0 : ℝ)..1, r * f (projIcc (0 : ℝ) 1 zero_le_one r) ^ 2) =
      ∫ r in (0 : ℝ)..1, r * f r ^ 2 :=
    intervalIntegral.integral_congr (fun r hr => by
      rw [uIcc_of_le zero_le_one] at hr
      show r * f (projIcc (0 : ℝ) 1 zero_le_one r) ^ 2 = r * f r ^ 2
      rw [heq r hr])
  rw [q2, q1 1 ⟨zero_le_one, le_rfl⟩, q3] at h
  exact h

lemma sharp (lam : ℝ) (hl0 : 0 < lam) (hl2 : lam ≤ 2)
    (hroot : lam * besselJ1 lam = 4 * besselJ0 lam) (C : ℝ) (hC : Admissible C) :
    4 / lam ^ 2 ≤ C := by
  have hl0' : lam ≠ 0 := hl0.ne'
  have hcJ0 := cont_J0
  have hcJ1 := cont_J1
  have hfc : Continuous (fun r : ℝ => lam * besselJ0 (lam * r)) := by fun_prop
  have h := hC (fun r => lam * besselJ0 (lam * r)) hfc.continuousOn
  have hl : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => lam * ρ) lam ρ := fun ρ => by
    simpa using (hasDerivAt_id' ρ).const_mul lam
  have hG : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => lam * ρ * besselJ1 (lam * ρ) / lam)
      (ρ * (lam * besselJ0 (lam * ρ))) ρ := by
    intro ρ
    have h1 := ((hasDeriv_xJ1 (lam * ρ)).comp ρ (hl ρ)).div_const lam
    exact h1.congr_deriv (by fsr)
  have hF : ∀ ρ : ℝ, (∫ r in (0 : ℝ)..ρ, r * (lam * besselJ0 (lam * r))) =
      ρ * besselJ1 (lam * ρ) := by
    intro ρ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG x)
      ((by fun_prop : Continuous fun r : ℝ => r * (lam * besselJ0 (lam * r))).intervalIntegrable _ _)]
    simp only [mul_zero, zero_mul, zero_div, sub_zero]
    fsr
  simp only [hF] at h
  have q1 : (∫ ρ in (0 : ℝ)..1, (ρ * besselJ1 (lam * ρ)) ^ 2 / ρ) =
      ∫ ρ in (0 : ℝ)..1, ρ * besselJ1 (lam * ρ) ^ 2 := by
    refine intervalIntegral.integral_congr (fun ρ _ => ?_)
    show (ρ * besselJ1 (lam * ρ)) ^ 2 / ρ = ρ * besselJ1 (lam * ρ) ^ 2
    rcases eq_or_ne ρ 0 with h0 | h0
    · rw [h0]; simp
    · fsr
  rw [q1] at h
  simp only [one_mul, mul_one] at h
  have hΓ : ∀ ρ : ℝ, HasDerivAt
      (fun ρ : ℝ => besselJ0 (lam * ρ) * (lam * ρ * besselJ1 (lam * ρ) / lam))
      (-besselJ1 (lam * ρ) * lam * (lam * ρ * besselJ1 (lam * ρ) / lam) +
        besselJ0 (lam * ρ) * (ρ * (lam * besselJ0 (lam * ρ)))) ρ := fun ρ =>
    ((hasDeriv_J0 (lam * ρ)).comp ρ (hl ρ)).mul (hG ρ)
  have hint : IntervalIntegrable (fun ρ : ℝ =>
      -besselJ1 (lam * ρ) * lam * (lam * ρ * besselJ1 (lam * ρ) / lam) +
        besselJ0 (lam * ρ) * (ρ * (lam * besselJ0 (lam * ρ)))) volume 0 1 :=
    (by fun_prop : Continuous fun ρ : ℝ =>
      -besselJ1 (lam * ρ) * lam * (lam * ρ * besselJ1 (lam * ρ) / lam) +
        besselJ0 (lam * ρ) * (ρ * (lam * besselJ0 (lam * ρ)))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hΓ x) hint
  have c1 : IntervalIntegrable (fun r : ℝ => 1 / lam * (r * (lam * besselJ0 (lam * r)) ^ 2))
      volume 0 1 :=
    (by fun_prop : Continuous fun r : ℝ =>
      1 / lam * (r * (lam * besselJ0 (lam * r)) ^ 2)).intervalIntegrable _ _
  have c2 : IntervalIntegrable (fun r : ℝ => lam * (r * besselJ1 (lam * r) ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun r : ℝ =>
      lam * (r * besselJ1 (lam * r) ^ 2)).intervalIntegrable _ _
  have q2 : (∫ ρ in (0 : ℝ)..1, (-besselJ1 (lam * ρ) * lam * (lam * ρ * besselJ1 (lam * ρ) / lam) +
        besselJ0 (lam * ρ) * (ρ * (lam * besselJ0 (lam * ρ))))) =
      1 / lam * (∫ r in (0 : ℝ)..1, r * (lam * besselJ0 (lam * r)) ^ 2) -
        lam * ∫ ρ in (0 : ℝ)..1, ρ * besselJ1 (lam * ρ) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub c1 c2]
    refine intervalIntegral.integral_congr (fun ρ _ => ?_)
    show -besselJ1 (lam * ρ) * lam * (lam * ρ * besselJ1 (lam * ρ) / lam) +
        besselJ0 (lam * ρ) * (ρ * (lam * besselJ0 (lam * ρ))) =
      1 / lam * (ρ * (lam * besselJ0 (lam * ρ)) ^ 2) - lam * (ρ * besselJ1 (lam * ρ) ^ 2)
    fsr
  rw [q2] at hftc
  simp only [mul_one, mul_zero, zero_mul, zero_div, sub_zero] at hftc
  have hI0 : 0 < ∫ r in (0 : ℝ)..1, r * (lam * besselJ0 (lam * r)) ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun r : ℝ =>
        r * (lam * besselJ0 (lam * r)) ^ 2).intervalIntegrable _ _) (fun x hx => ?_) zero_lt_one
    have hy0 : 0 ≤ lam * x := (mul_pos hl0 hx.1).le
    have hy2 : lam * x < 2 := by nlinarith [mul_lt_mul_of_pos_left hx.2 hl0]
    have hb := (J_bounds (lam * x) hy0 hy2.le).2.1
    have hJ : 0 < besselJ0 (lam * x) := by
      nlinarith [mul_pos (sub_pos.2 hy2) (by linarith : (0 : ℝ) < 2 + lam * x)]
    exact mul_pos hx.1 (pow_pos (mul_pos hl0 hJ) 2)
  obtain ⟨I0, hI0e⟩ : ∃ I0 : ℝ, I0 = ∫ r in (0 : ℝ)..1, r * (lam * besselJ0 (lam * r)) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨I1, hI1e⟩ : ∃ I1 : ℝ, I1 = ∫ ρ in (0 : ℝ)..1, ρ * besselJ1 (lam * ρ) ^ 2 := ⟨_, rfl⟩
  rw [← hI0e, ← hI1e] at hftc
  rw [← hI0e] at hI0
  rw [← hI0e, ← hI1e] at h
  have e3 : lam * besselJ1 lam / lam = besselJ1 lam := by fsr
  rw [e3] at hftc
  have h3 : lam * besselJ1 lam ^ 2 = 4 * (1 / lam * I0 - lam * I1) := by
    rw [hftc]; linear_combination (besselJ1 lam) * hroot
  have h4 : lam ^ 2 * besselJ1 lam ^ 2 = 4 * I0 - 4 * lam ^ 2 * I1 := by
    have : lam ^ 2 * besselJ1 lam ^ 2 = lam * (lam * besselJ1 lam ^ 2) := by ring
    rw [this, h3]; fsr
  have h5 := mul_le_mul_of_nonneg_left h (sq_nonneg lam)
  have h6 : 4 * I0 ≤ C * lam ^ 2 * I0 := by nlinarith
  have h7 : 4 ≤ C * lam ^ 2 := le_of_mul_le_mul_right h6 hI0
  rw [div_le_iff₀ (by positivity)]
  exact h7

end MO364141

theorem OMA.solution : type_of% @OMA.S_mo_364141_c2.main := by
  obtain ⟨τ, hτ1, hτ2, hτ0⟩ := MO364141.exists_tau
  have hta : (0 : ℝ) < MO364141.ta := by norm_num [MO364141.ta]
  have htb : MO364141.tb < 1 := by norm_num [MO364141.tb]
  have hτpos : 0 < τ := lt_of_lt_of_le hta hτ1
  have hτ1' : τ < 1 := lt_of_le_of_lt hτ2 htb
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = 2 * Real.sqrt τ := ⟨_, rfl⟩
  have hsq : lam ^ 2 = 4 * τ := by
    rw [hlam, mul_pow, Real.sq_sqrt hτpos.le]; norm_num
  have hl0 : 0 < lam := by rw [hlam]; exact mul_pos two_pos (Real.sqrt_pos.2 hτpos)
  have hl2 : lam ≤ 2 := by
    have : Real.sqrt τ ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; exact hτ1'.le⟩
    rw [hlam]; linarith
  have hroot : lam * besselJ1 lam = 4 * besselJ0 lam := by
    have h := MO364141.g_eq lam
    rw [show lam ^ 2 / 4 = τ by rw [hsq]; ring, hτ0] at h
    linarith
  refine ⟨lam, ⟨⟨hl0, hroot⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro x ⟨hx0, hx⟩
    by_contra hlt
    rw [not_le] at hlt
    have hs0 : 0 ≤ x ^ 2 / 4 := by positivity
    have hsτ : x ^ 2 / 4 < τ := by
      nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : (0 : ℝ) < lam + x)]
    have hg : MO364141.gam (x ^ 2 / 4) = 0 := by rw [← MO364141.g_eq]; linarith
    have := MO364141.mono_gam ⟨hs0, by linarith⟩ ⟨hτpos.le, hτ1'.le⟩ hsτ
    rw [hg, hτ0] at this
    exact lt_irrefl _ this
  · exact MO364141.adm lam hl0 hl2 hroot
  · intro C hC
    exact MO364141.sharp lam hl0 hl2 hroot C hC
  · rw [hsq, show (4 : ℝ) / (4 * τ) = 1 / τ by field_simp]
    have h1 : 1 / τ ≤ 1 / MO364141.ta := one_div_le_one_div_of_le hta hτ1
    have h2 : 1 / MO364141.tb ≤ 1 / τ := one_div_le_one_div_of_le hτpos hτ2
    have h3 : 1 / MO364141.ta < 1.0986702957852257 + 1 / 10 ^ 15 := by norm_num [MO364141.ta]
    have h4 : (1.0986702957852257 : ℝ) - 1 / 10 ^ 15 < 1 / MO364141.tb := by
      norm_num [MO364141.tb]
    rw [abs_lt]; constructor <;> linarith
