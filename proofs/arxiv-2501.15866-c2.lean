import OMAStatements.S_arxiv_2501_15866_c2

/-!
# Proof of the complete zero-location theorems for the partial theta function

Source: https://arxiv.org/abs/2501.15866
Author: Vladimir Petrov Kostov
Credit: @pankajarm, @AkiRA-COM-FP, @alireza-karimi, @Cameron-Lyons

Prior edition credits:
- Parent statement `statements/arxiv-2501.15866.lean` (PR #64265): @AkiRA-COM-FP.
- Parent first proof `proofs/arxiv-2501.15866.lean` (PR #73369): @alireza-karimi.
- Parent shortened proof on `main` (blob `366bb993ef8c`): @Cameron-Lyons.
- This completing edition `arxiv-2501.15866-c2`: @pankajarm.

Live review status of parent `arxiv-2501.15866`:
- Listed in `content/open_review.json` under `known` (2026-12-01), noting that the parent
  statement formalizes only Theorem 1 of Kostov (arXiv:2501.15866).
- Not listed in `content/community_review.json`.

Proof outline:
1. Theorem 1 (parent conjunct): reuses the shortened bilateral Poisson-summation and alternating-
   sum proof on `main` (`disk`, `large_q_bound`, `small`).
2. Theorem 3 (left half-disk `‖z‖ < 49.8`): builds a self-contained Argument Principle engine
   (`circleIntegral_logDeriv_eq_card`, `circleIntegral_logDeriv_eq_of_re_pos`) and shows
   `Re(θ(q, z) / z^m) > 0` on circles `‖z‖ = q^{-(m + 1/2)}` (via direct term dominance for
   `q ≤ 1/5` and Poisson summation for `q ∈ [1/5, 1)` when `R_m ≥ 49.8 q`). Hence every annulus
   `R_m < ‖z‖ < R_{m+1}` contains exactly one zero, ruling out nonreal conjugate pairs.
3. Theorem 2(2) (zero-free right half-plane for `q ∈ (0, (1/5)^(1/4)]`): splits `θ(q, i y)` into
   real and imaginary parts in terms of `θ(q^4, -q^{-1} y^2)` and `θ(q^4, -q y^2)`, localizes all
   zeros of `θ(q^4, ·)` into disjoint intervals mod 8 via sign changes and the exact zero count,
   rules out purely imaginary zeros, and applies a rectangle Argument Principle homotopy from
   `q = 1/9` (`small`) to `q`.
4. Theorem 2(1) (sharpness of outer radius `exp(π / 2)`): for `w₀ = t₀ (1 + i)` with
   `t₀ ∈ (max(1, log(max r 1)), π / 2)` and small `a = e^{-n}`, uses Poisson summation and the
   circle Argument Principle on a unit disk around `w₁ = w₀ + a d_a / (w₀ - a / 2)` to produce a
   nonreal zero of `θ(e^{-a}, e^w)` with `Re(e^w) > 0` and `‖e^w‖ > r`.
-/

namespace OMA.P_arxiv_2501_15866_c2

open Filter Complex MeasureTheory OMA.S_arxiv_2501_15866_c2

private theorem triangle_succ (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private theorem triangle_twice (n : ℕ) :
    2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [triangle_succ, Nat.mul_add, ih]
      ring

private noncomputable def term (q : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (q : ℂ) ^ (n * (n + 1) / 2) * z ^ n

private theorem term_zero (q : ℝ) (z : ℂ) : term q z 0 = 1 := by
  simp [term]

private theorem term_succ (q : ℝ) (z : ℂ) (n : ℕ) :
    term q z (n + 1) = term q z n * ((q : ℂ) ^ (n + 1) * z) := by
  simp only [term, triangle_succ, pow_add, pow_one]
  ring

private theorem norm_term_succ {q : ℝ} (hq : 0 ≤ q) (z : ℂ) (n : ℕ) :
    ‖term q z (n + 1)‖ = ‖term q z n‖ * (q ^ (n + 1) * ‖z‖) := by
  rw [term_succ]
  simp [norm_pow, abs_of_nonneg hq]

private theorem tendsto_term_ratio {q : ℝ} (hq : 0 < q) (hq' : q < 1) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ q ^ (n + 1) * ‖z‖) atTop (nhds 0) := by
  simpa [pow_succ, mul_assoc] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const (q * ‖z‖)

private theorem summable_term {q : ℝ} (hq : 0 < q) (hq' : q < 1) (z : ℂ) :
    Summable (term q z) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [(tendsto_term_ratio hq hq' z).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
  rw [norm_term_succ hq.le, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hn.le (norm_nonneg _)

private theorem geometric_bound {f : ℕ → ℂ} {C r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n, ‖f n‖ ≤ C * r ^ n) :
    Summable f ∧ ‖∑' n, f n‖ ≤ C * (1 - r)⁻¹ := by
  have hg := (summable_geometric_of_lt_one hr hr').mul_left C
  have hf := hg.of_norm_bounded h
  refine ⟨hf, (norm_tsum_le_tsum_norm hf.norm).trans ?_⟩
  simpa only [tsum_mul_left, tsum_geometric_of_lt_one hr hr'] using hf.norm.tsum_mono hg h


-- The same terms majorize their first differences after scaling by qz.
private lemma disk {q : ℝ} (hq : 0 < q) (h : q < 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (he : partialTheta q z = 0) : False := by
  let f := term q z
  have hs : Summable f := summable_term hq h z
  have ht := (summable_nat_add_iff 1).mpr hs
  change ∑' n, f n = 0 at he
  have e := hs.tsum_eq_zero_add
  rw [he,show f 0=1 from term_zero ..] at e
  have b (n : ℕ) : ‖q*z*f n - f (n+1)‖ ≤ q*(‖f n‖-‖f (n+1)‖) := by
    have hp : q^(n+1) ≤ q := by
      simpa using (pow_le_pow_of_le_one hq.le h.le (by omega : 1 ≤ n+1))
    dsimp [f]
    rw [norm_term_succ hq.le,term_succ,mul_comm _ (term q z n),← mul_sub,← sub_mul,
      ← Complex.ofReal_pow,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp)]
    have t : (q-q^(n+1))*‖z‖ ≤ q*(1-q^(n+1)*‖z‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hz hq.le,
        mul_le_mul_of_nonneg_right h.le (show 0 ≤ q^(n+1)*‖z‖ by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left t (norm_nonneg (term q z n))]
  have t := (norm_tsum_le_tsum_norm ((hs.mul_left (q*z)).sub ht).norm).trans
    (((hs.mul_left (q*z)).sub ht).norm.tsum_mono ((hs.norm.sub ht.norm).mul_left q) b)
  rw [(hs.mul_left (q*z)).tsum_sub ht,tsum_mul_left,he,eq_neg_of_add_eq_zero_right e.symm,
    tsum_mul_left,hs.norm.tsum_sub ht.norm,hs.norm.tsum_eq_zero_add] at t
  simp [f,term_zero] at t
  linarith

private lemma functional {q : ℝ} (hq : 0 < q) (h : q < 1) (z : ℂ) :
    partialTheta q z = 1 + q*z*partialTheta q (q*z) := by
  change ∑' n,term q z n = 1+q*z*∑' n,term q (q*z) n
  rw [(summable_term hq h z).tsum_eq_zero_add,term_zero,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [term_succ]
  simp only [term,mul_pow,pow_succ]
  ring

-- At a point w of norm at most three, the series differs from 1 by at most 1/2.
private lemma nearOne {q : ℝ} (hq : 0 < q) (h : q ≤ 1/9) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    ‖partialTheta q w - 1‖ ≤ 1/2 := by
  have t (n : ℕ) : ‖term q w n‖ ≤ (1/3 : ℝ)^n := by
    induction n with
    | zero => simp [term_zero]
    | succ n ih =>
      rw [norm_term_succ hq.le,pow_succ (1/3:ℝ)]
      have hh : q^(n+1) ≤ 1/9 := le_trans (by
        simpa using pow_le_pow_of_le_one hq.le (show q ≤ 1 by linarith) (by omega : 1 ≤ n+1)) h
      gcongr
      exact (mul_le_mul hh hw (norm_nonneg _) (by norm_num)).trans (by norm_num)
  change ‖(∑' n,term q w n) - 1‖ ≤ _
  rw [(summable_term hq (by linarith) w).tsum_eq_zero_add,term_zero,add_sub_cancel_left]
  refine (geometric_bound (C:=1/3) (r:=1/3) (by norm_num) (by norm_num)
    (fun n => by rw [← pow_succ'];exact t (n+1))).2.trans (by norm_num)

private lemma small {q : ℝ} (hq : 0 < q) (h : q ≤ 1/9) (z : ℂ) (hz : 0 ≤ z.re) :
    1/2 ≤ ‖partialTheta q z‖ := by
  have hq' : q < 1 := by linarith
  obtain ⟨n,hn⟩ := ((tendsto_term_ratio hq hq' z).eventually_le_const
    (show (0:ℝ) < 3 by norm_num)).exists
  induction n generalizing z
  all_goals
    let w := (q:ℂ)*z
    have hw : ‖w‖=q*‖z‖ := by simp [w,abs_of_pos hq]
    have hr : 0 ≤ w.re := by simpa [w] using mul_nonneg hq.le hz
    rw [functional hq hq']
    change 1/2 ≤ ‖1 + w * partialTheta q w‖
    by_cases hc : ‖w‖ ≤ 3
    · have h₁ : 1 ≤ ‖1+w‖ := by
        simpa using (show 1 ≤ (1+w).re from by simp [hr]).trans (re_le_norm _)
      have h₂ : ‖w‖ ≤ ‖1+w‖ := by
        apply Real.sqrt_le_sqrt
        simp [normSq_add]
        linarith
      have t := norm_add_le (1+w*partialTheta q w) (-(w*(partialTheta q w-1)))
      rw [show 1+w*partialTheta q w+ -(w*(partialTheta q w-1))=1+w by ring,
        norm_neg,norm_mul w] at t
      linarith [mul_le_mul_of_nonneg_left (nearOne hq h hc) (norm_nonneg w)]
    first
    | rw [hw] at hc
      simp at hn
      exact (hc hn).elim
    | rename_i n ih
      have b := ih w hr (by rw [hw,← mul_assoc,← pow_succ]; exact hn)
      have t := norm_sub_le (1+w*partialTheta q w) 1
      rw [add_sub_cancel_left,norm_one,norm_mul] at t
      nlinarith

private noncomputable def bilateralTerm (a : ℝ) (u : ℂ) (n : ℤ) : ℂ :=
  Complex.exp (-(a : ℂ) / 2 * (n : ℂ)^2 + u * n)

private theorem bilateral_term_nonneg {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : z ≠ 0)
    (n : ℕ) :
    bilateralTerm (-Real.log q) (Complex.log z - ((-Real.log q : ℝ) : ℂ) / 2) n =
      term q z n := by
  have ht : (2 : ℂ) * (↑(n * (n + 1) / 2) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
    exact_mod_cast triangle_twice n
  have h : (-(↑(-Real.log q) : ℂ) / 2 * ((n : ℂ)^2) +
      (Complex.log z - (↑(-Real.log q) : ℂ) / 2) * n) =
      (↑(n * (n + 1) / 2) : ℂ) * (↑(Real.log q) : ℂ) + (n : ℂ) * Complex.log z := by
    push_cast
    linear_combination (-(↑(Real.log q) : ℂ) / 2) * ht
  rw [bilateralTerm, Int.cast_natCast, h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
    ← Complex.ofReal_exp, Real.exp_log hq, Complex.exp_log hz]
  rfl

-- The negative-index terms form a tail dominated by a geometric series.
private theorem bilateral_negative_bound {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 5 ≤ ‖z‖) :
    Summable (fun n : ℕ ↦ bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(n + 1))) ∧
      ‖∑' n : ℕ, bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(n + 1))‖ ≤ 1 / 4 := by
  have hR : 0 < ‖z‖ := by linarith
  have hpow : Real.exp (-Real.log ‖z‖) ≤ 1 / 5 := by
    rw [Real.exp_neg, Real.exp_log hR]
    exact inv_le_comm₀ hR (by norm_num) |>.2 (by simpa using hz)
  have h := geometric_bound (C := 1 / 5) (r := 1 / 5) (by norm_num) (by norm_num) (f :=
    fun n : ℕ ↦ bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(n + 1))) ?_
  · have hc : (1 / 5 : ℝ) * (1 - 1 / 5)⁻¹ = 1 / 4 := by norm_num
    rwa [hc] at h
  · intro n
    have hcalc : ‖bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(↑n + 1))‖ =
        Real.exp (-a / 2 * ((n : ℝ) + 1) * n - ((n : ℝ) + 1) * Real.log ‖z‖) := by
      rw [bilateralTerm, Complex.norm_exp]
      push_cast
      simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.log_re]
      ring
    rw [hcalc, ← pow_succ']
    calc
      _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (-Real.log ‖z‖)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have hp := mul_nonneg (mul_nonneg ha.le (show 0 ≤ (n : ℝ) + 1 by positivity))
          (show 0 ≤ (n : ℝ) by positivity)
        nlinarith
      _ = Real.exp (-Real.log ‖z‖) ^ (n + 1) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hpow _

private noncomputable def transformed (t v d : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (((-Real.pi / t : ℝ) : ℂ) * ((n : ℂ) - (v : ℂ) + (d : ℂ) * I)^2)

private theorem transformed_norm (t v d : ℝ) (n : ℤ) :
    ‖transformed t v d n‖ = Real.exp ((Real.pi / t) * (d^2 - ((n : ℝ) - v)^2)) := by
  rw [transformed, Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

private theorem exp_neg_four_bound : Real.exp (-4) ≤ 1 / 16 := by
  rw [Real.exp_neg]
  have h : Real.exp 4 = Real.exp 1 ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 4
  rw [h]
  have he : 2 ≤ Real.exp 1 := Real.exp_one_gt_two.le
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he 4
  exact (inv_le_comm₀ (by positivity) (by norm_num)).2 (by norm_num at hp ⊢; exact hp)

private theorem transformed_term_bound {t v d : ℝ} (ht : 0 < t) (ht' : t ≤ 3 / 8)
    (hv : |v| ≤ 1 / 4) {n : ℤ} (hn : 1 ≤ |(n : ℝ)|) :
    ‖transformed t v d n‖ ≤ ‖transformed t v d 0‖ * Real.exp (-4 * |(n : ℝ)|) := by
  rw [transformed_norm, transformed_norm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Int.cast_zero, zero_sub, neg_sq]
  have hp : 8 ≤ Real.pi / t := (le_div_iff₀ ht).2 (by linarith [Real.pi_gt_three])
  have hm : (n : ℝ) * v ≤ |(n : ℝ)| * (1 / 4) := calc
    _ ≤ |(n : ℝ) * v| := le_abs_self _
    _ = |(n : ℝ)| * |v| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have hx : |(n : ℝ)| / 2 ≤ ((n : ℝ) - v)^2 - v^2 := by
    have ha := mul_nonneg (abs_nonneg (n : ℝ)) (sub_nonneg.mpr hn)
    nlinarith only [ha, hm, sq_abs (n : ℝ)]
  have hy := mul_le_mul hp hx (by positivity : 0 ≤ |(n : ℝ)| / 2)
    (le_trans (by norm_num : (0 : ℝ) ≤ 8) hp)
  nlinarith only [hy]

private theorem transformed_sum_bound {t v d : ℝ} (ht : 0 < t) (ht' : t ≤ 3 / 8)
    (hv : |v| ≤ 1 / 4) :
    ‖transformed t v d 0‖ * (13 / 15) ≤ ‖∑' n : ℤ, transformed t v d n‖ := by
  let C := ‖transformed t v d 0‖
  have aux (g : ℕ → ℤ) (hg : ∀ n, |(g n:ℝ)| = n+1) :
      Summable (fun n => transformed t v d (g n)) ∧
      ‖∑' n, transformed t v d (g n)‖ ≤ C/15 := by
    rw [show C/15=C/16*(1-1/16)⁻¹ by ring]
    apply geometric_bound (by norm_num) (by norm_num)
    intro n
    have h : 1 ≤ |(g n:ℝ)| := by rw [hg]; simp
    refine (transformed_term_bound ht ht' hv h).trans ?_
    rw [hg, mul_comm (-4:ℝ),← Nat.cast_succ, Real.exp_nat_mul]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_four_bound _) (norm_nonneg _)).trans
        (by rw [pow_succ']; unfold C; exact le_of_eq (by ring))
  have hp := aux (fun n => (n:ℤ)+1) (by intro n;push_cast; exact abs_of_nonneg (by positivity))
  have hn := aux (fun n => -((n:ℤ)+1)) (by intro n;push_cast;rw [abs_neg,abs_of_nonneg (by positivity)])
  have hpos : Summable (fun n : ℕ ↦ transformed t v d (n : ℤ)) := by
    apply (summable_nat_add_iff 1).1
    simpa only [Nat.cast_add, Nat.cast_one] using hp.1
  rw [tsum_of_nat_of_neg_add_one hpos hn.1,hpos.tsum_eq_zero_add]
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one]
  have h (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a+b‖ := by
    simpa using norm_sub_norm_le a (-b)
  refine le_trans ?_ (h _ _)
  have hk := h (transformed t v d 0) (∑' n : ℕ, transformed t v d ((n:ℤ)+1))
  unfold C at hp hn
  linarith [hp.2,hn.2]

-- Apply the Gaussian transformation and bound the transformed sum by its term at zero.
private theorem bilateral_large_bound {a b φ : ℝ} (ha : 0 < a) (ha' : a ≤ 9 / 4)
    (hb : Real.log 5 ≤ b) (hφ : |φ| ≤ Real.pi / 2) :
    1 / 4 < ‖∑' n : ℤ, bilateralTerm a
      ((↑(b - a / 2) : ℂ) + (φ : ℂ) * I) n‖ := by
  let t := a / (2 * Real.pi)
  let v := φ / (2 * Real.pi)
  let d := (b - a / 2) / (2 * Real.pi)
  let u : ℂ := (↑(b - a / 2) : ℂ) + (φ : ℂ) * I
  have hπ := Real.pi_pos
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 3 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith [Real.pi_gt_three]
  have hv : |v| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith
  have hL : Real.pi / 2 ≤ Real.log 5 := by
    linarith [Real.pi_lt_d2, Real.log_five_gt_d9]
  have hL' : Real.log 5 ≤ 2 := by linarith [Real.log_five_lt_d9]
  have hsq : (b - a / 2)^2 ≥ (Real.log 5 - a / 2)^2 := by
    have hpos : 0 ≤ Real.log 5 - a / 2 := by linarith [Real.log_five_gt_d9]
    exact pow_le_pow_left₀ hpos (by linarith) _
  have hφsq : φ^2 ≤ (Real.log 5)^2 := by
    rw [← sq_abs φ]
    exact pow_le_pow_left₀ (abs_nonneg _) (hφ.trans hL) _
  have hExp : -1 ≤ (Real.pi / t) * (d^2 - v^2) := by
    have he : (Real.pi / t) * (d^2 - v^2) = ((b - a / 2)^2 - φ^2) / (2 * a) := by
      dsimp [t, d, v]
      field_simp [hπ.ne', ha.ne']
    rw [he]
    apply (le_div_iff₀ (by positivity : 0 < 2 * a)).2
    nlinarith [mul_le_mul_of_nonneg_left hL' ha.le, sq_nonneg a]
  have hC : 1 / 3 < ‖transformed t v d 0‖ := by
    rw [transformed_norm]
    simp only [Int.cast_zero, zero_sub, neg_sq]
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr hExp)
    rw [Real.exp_neg]
    rw [one_div]
    exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).2 Real.exp_one_lt_three
  have hsum := transformed_sum_bound ht ht' hv (d := d)
  have htcast : (t : ℂ) = (a : ℂ) / (2 * (Real.pi : ℂ)) := by
    simp [t, Complex.ofReal_div, Complex.ofReal_mul]
  have hleft (n : ℤ) :
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (n : ℂ)^2 +
        2 * (Real.pi : ℂ) * (u / ↑(2 * Real.pi : ℝ)) * n) = bilateralTerm a u n := by
    rw [bilateralTerm, htcast]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hπ.ne']
  have hshift : I * (u / ↑(2 * Real.pi : ℝ)) = -(v : ℂ) + (d : ℂ) * I := by
    apply Complex.ext <;> simp only [u,v,d,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im] <;> simp
  have hright (n : ℤ) :
      Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
        ((n : ℂ) + I * (u / ↑(2 * Real.pi : ℝ)))^2) = transformed t v d n := by
    simp only [transformed,hshift,Complex.ofReal_div,Complex.ofReal_neg]
    congr 2
    ring
  have h := Complex.tsum_exp_neg_quadratic (a := (t : ℂ)) (by simpa using ht)
    (u / ↑(2 * Real.pi : ℝ))
  simp_rw [hleft, hright] at h
  change 1 / 4 < ‖∑' n : ℤ, bilateralTerm a u n‖
  rw [h, norm_mul, norm_div, norm_one]
  have hfactor : 1 ≤ 1 / ‖(t : ℂ) ^ (1 / 2 : ℂ)‖ := by
    rw [show (1 / 2 : ℂ) = (↑(1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real,
      Complex.norm_of_nonneg ht.le]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).2
      (by simpa using Real.rpow_le_one ht.le (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left (norm_nonneg _) hfactor)
  linarith

private theorem large_q_bound {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hq4 : 1 / 9 ≤ q)
    {z : ℂ} (hre : 0 ≤ z.re) (hz : 5 ≤ ‖z‖) :
    partialTheta q z ≠ 0 := by
  let a := -Real.log q
  let u := Complex.log z - (a : ℂ) / 2
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq hq')
  have ha' : a ≤ 9 / 4 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 9) hq4
    rw [one_div, Real.log_inv, show (9:ℝ) = 3^2 by norm_num, Real.log_pow] at h
    dsimp [a]
    norm_num at h
    linarith [Real.log_three_lt_d9]
  have hz' : z ≠ 0 := by
    intro he
    norm_num [he] at hz
  have hu : u = (↑(Real.log ‖z‖ - a / 2) : ℂ) + (z.arg : ℂ) * I := by
    apply Complex.ext <;> simp [u, Complex.log_re, Complex.log_im, Complex.mul_re, Complex.mul_im]
  have hlarge : 1 / 4 < ‖∑' n : ℤ, bilateralTerm a u n‖ := by
    rw [hu]
    exact bilateral_large_bound ha ha' (Real.log_le_log (by norm_num) hz)
      (Complex.abs_arg_le_pi_div_two_iff.2 hre)
  have hneg := bilateral_negative_bound ha hz
  have hterm (n : ℕ) : bilateralTerm a u n = term q z n :=
    bilateral_term_nonneg hq hz' n
  have hpos : Summable (fun n : ℕ ↦ bilateralTerm a u n) := by
    simp_rw [hterm]
    exact summable_term hq hq' z
  intro hzero
  change (∑' n, term q z n) = 0 at hzero
  rw [tsum_of_nat_of_neg_add_one hpos hneg.1] at hlarge
  simp_rw [hterm] at hlarge
  rw [hzero, zero_add] at hlarge
  exact (not_lt_of_ge hneg.2) hlarge


/-- Peeling a zero of an entire function preserves entirety. -/
private lemma differentiable_dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) := by
  rw [← differentiableOn_univ] at hf ⊢
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hf

/-- An entire function `f` that does not vanish everywhere on a compact set `K` has only finitely
many zeros in `K`, and can be factored as `(∏ w ∈ L, (z - w)) * g z` with `g` entire and
nonvanishing on `K`. -/
private theorem factor_zeros_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {K : Set ℂ}
    (hK : IsCompact K) (hne : ∃ z₀ : ℂ, f z₀ ≠ 0) :
    ∃ (L : List ℂ) (g : ℂ → ℂ),
      (∀ w ∈ L, w ∈ K) ∧
      Differentiable ℂ g ∧
      (∀ z ∈ K, g z ≠ 0) ∧
      (∀ z : ℂ, f z = (L.map (fun w => z - w)).prod * g z) := by
  have han : AnalyticOnNhd ℂ f Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hf.differentiableOn
  have hnot_ev : ∀ c : ℂ, ¬ (∀ᶠ z in nhds c, f z = 0) := by
    intro c hc
    obtain ⟨z₀, hz₀⟩ := hne
    exact hz₀ (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ c) hc (Set.mem_univ z₀))
  have hZ_fin : ({z ∈ K | f z = 0} : Set ℂ).Finite := by
    by_contra hinf
    obtain ⟨c, _, hc_acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (fun _ h => h.1)
    rcases (han c (Set.mem_univ c)).eventually_eq_zero_or_eventually_ne_zero with h0 | h1
    · exact hnot_ev c h0
    · rw [accPt_iff_frequently] at hc_acc
      rw [eventually_nhdsWithin_iff] at h1
      have : ∃ᶠ z in nhds c, f z = 0 ∧ f z ≠ 0 :=
        (hc_acc.and_eventually h1).mono fun z ⟨⟨hzne, _, hz0⟩, h⟩ => ⟨hz0, h hzne⟩
      exact (this.exists).elim fun _ ⟨h1, h2⟩ => h2 h1
  have peel_point : ∀ (h : ℂ → ℂ) (_ : Differentiable ℂ h) (_ : ∃ z₀, h z₀ ≠ 0) (c : ℂ),
      ∃ (n : ℕ) (h' : ℂ → ℂ), Differentiable ℂ h' ∧ h' c ≠ 0 ∧
        (∀ z, h z = (z - c) ^ n * h' z) := by
    intro h hh h_ne c
    have hhan : AnalyticOnNhd ℂ h Set.univ :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hh.differentiableOn
    have hnot : ¬ (∀ᶠ z in nhds c, h z = 0) := by
      intro hc
      obtain ⟨z₀, hz₀⟩ := h_ne
      exact hz₀ (hhan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ c) hc (Set.mem_univ z₀))
    obtain ⟨n, q, hq_an, hqc, hev⟩ :=
      (hhan c (Set.mem_univ c)).exists_eventuallyEq_pow_smul_nonzero_iff.2 hnot
    clear hhan hnot
    induction n generalizing h with
    | zero =>
      refine ⟨0, h, hh, ?_, fun z => by simp⟩
      have hc0 : h c = q c := by simpa using hev.self_of_nhds
      rwa [hc0]
    | succ n ih =>
      have hc0 : h c = 0 := by
        have := hev.self_of_nhds
        simpa [pow_succ] using this
      let h1 := dslope h c
      have hh1 : Differentiable ℂ h1 := differentiable_dslope_entire hh c
      have hfac : ∀ z, h z = (z - c) * h1 z := by
        intro z
        have := sub_smul_dslope h c z
        rw [hc0, sub_zero, smul_eq_mul] at this
        exact this.symm
      have hopen : ∀ᶠ z in nhdsWithin c {c}ᶜ, h1 z = (z - c) ^ n • q z := by
        filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z hz hzne
        have hsub : z - c ≠ 0 := sub_ne_zero.mpr hzne
        have heq : (z - c) * h1 z = (z - c) * ((z - c) ^ n • q z) := by
          rw [← hfac z, hz, smul_eq_mul, smul_eq_mul, pow_succ']
          ring
        exact mul_left_cancel₀ hsub heq
      have hcont2 : ContinuousAt (fun z => (z - c) ^ n • q z) c :=
        ((continuousAt_id.sub continuousAt_const).pow n).smul hq_an.continuousAt
      have heq_c : h1 c = (c - c) ^ n • q c := by
        have ht1 : Tendsto h1 (nhdsWithin c {c}ᶜ) (nhds (h1 c)) :=
          hh1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (fun z => (z - c) ^ n • q z) (nhdsWithin c {c}ᶜ)
            (nhds ((c - c) ^ n • q c)) :=
          hcont2.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique (ht1.congr' hopen) ht2
      have hev1 : ∀ᶠ z in nhds c, h1 z = (z - c) ^ n • q z := by
        rw [eventually_nhdsWithin_iff] at hopen
        filter_upwards [hopen] with z hz
        by_cases hzc : z = c
        · subst hzc; exact heq_c
        · exact hz hzc
      have h1_ne : ∃ z₀, h1 z₀ ≠ 0 := by
        obtain ⟨z₀, hz₀⟩ := h_ne
        refine ⟨z₀, fun h0 => hz₀ ?_⟩
        rw [hfac z₀, h0, mul_zero]
      obtain ⟨m, h', hh', hh'c, hfac'⟩ := ih h1 hh1 h1_ne hev1
      refine ⟨m + 1, h', hh', hh'c, fun z => ?_⟩
      rw [hfac z, hfac' z, pow_succ']
      ring
  -- Now peel each zero in Z.toFinset by induction on Finset!
  have peel_finset : ∀ (S : Finset ℂ) (h : ℂ → ℂ), Differentiable ℂ h → (∃ z₀, h z₀ ≠ 0) →
      (∀ w ∈ S, w ∈ K) →
      ∃ (L : List ℂ) (g : ℂ → ℂ),
        (∀ w ∈ L, w ∈ K) ∧
        Differentiable ℂ g ∧
        (∀ z ∈ S, g z ≠ 0) ∧
        (∀ z : ℂ, h z = (L.map (fun w => z - w)).prod * g z) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro h hh _ _
      exact ⟨[], h, by simp, hh, by simp, fun z => by simp⟩
    | insert c S hcS ih =>
      intro h hh h_ne hSK
      obtain ⟨n, h1, hh1, hh1c, hfac1⟩ := peel_point h hh h_ne c
      have h1_ne : ∃ z₀, h1 z₀ ≠ 0 := ⟨c, hh1c⟩
      obtain ⟨L, g, hLK, hg, hgS, hfac2⟩ := ih h1 hh1 h1_ne (fun w hw => hSK w (Finset.mem_insert_of_mem hw))
      refine ⟨List.replicate n c ++ L, g, ?_, hg, ?_, ?_⟩
      · intro w hw
        simp only [List.mem_append, List.mem_replicate] at hw
        rcases hw with ⟨_, rfl⟩ | hw
        · exact hSK w (Finset.mem_insert_self w S)
        · exact hLK w hw
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · intro hgz
          apply hh1c
          rw [hfac2 z, hgz, mul_zero]
        · exact hgS z hzS
      · intro z
        rw [hfac1 z, hfac2 z, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
        ring
  obtain ⟨L, g, hLK, hg, hgS, hfac⟩ :=
    peel_finset hZ_fin.toFinset f hf hne (fun w hw => (hZ_fin.mem_toFinset.mp hw).1)
  refine ⟨L, g, hLK, hg, ?_, hfac⟩
  intro z hzK hgz
  have hfz : f z = 0 := by rw [hfac z, hgz, mul_zero]
  exact hgS z (hZ_fin.mem_toFinset.mpr ⟨hzK, hfz⟩) hgz

/-- Derivative of a factored product `(∏ w ∈ L, (z - w)) * g z` divided by itself. -/
private lemma deriv_div_factored {f g : ℂ → ℂ} {L : List ℂ}
    (hg : Differentiable ℂ g)
    (hfac : ∀ z, f z = (L.map (fun w => z - w)).prod * g z)
    {z : ℂ} (hfz : f z ≠ 0) :
    deriv f z / f z = (L.map (fun w => (z - w)⁻¹)).sum + deriv g z / g z := by
  have hgz : g z ≠ 0 := by
    intro h; apply hfz; rw [hfac z, h, mul_zero]
  have hLne : ∀ w ∈ L, z - w ≠ 0 := by
    intro w hw h0
    apply hfz
    rw [hfac z]
    have hprod0 : (L.map (fun w => z - w)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨w, hw, h0⟩)
    rw [hprod0, zero_mul]
  -- Induct on L to compute HasDerivAt!
  have hderiv : ∀ (M : List ℂ), (∀ w ∈ M, z - w ≠ 0) →
      HasDerivAt (fun x => (M.map (fun w => x - w)).prod)
        ((M.map (fun w => z - w)).prod * (M.map (fun w => (z - w)⁻¹)).sum) z := by
    intro M
    induction M with
    | nil =>
      intro _
      simpa using hasDerivAt_const z (1 : ℂ)
    | cons a M ih =>
      intro hM
      have ha : z - a ≠ 0 := hM a (List.mem_cons_self ..)
      have hM' : ∀ w ∈ M, z - w ≠ 0 := fun w hw => hM w (List.mem_cons_of_mem a hw)
      have h1 : HasDerivAt (fun x => x - a) 1 z := (hasDerivAt_id z).sub_const a
      have h2 := ih hM'
      have hmul := h1.mul h2
      have hmul' : HasDerivAt (fun x => (List.map (fun w => x - w) (a :: M)).prod)
          (1 * (List.map (fun w => z - w) M).prod +
            (z - a) * ((List.map (fun w => z - w) M).prod * (List.map (fun w => (z - w)⁻¹) M).sum)) z :=
        hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp)
      refine hmul'.congr_deriv ?_
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      field_simp [ha]
  have hprod_ne : (L.map (fun w => z - w)).prod ≠ 0 := by
    intro h; apply hfz; rw [hfac z, h, zero_mul]
  have hf_has : HasDerivAt f
      (((L.map (fun w => z - w)).prod * (L.map (fun w => (z - w)⁻¹)).sum) * g z +
        (L.map (fun w => z - w)).prod * deriv g z) z := by
    have hfn : f = fun x => (L.map (fun w => x - w)).prod * g x := funext hfac
    rw [hfn]
    exact (hderiv L hLne).mul (hg z).hasDerivAt
  rw [hf_has.deriv, hfac z]
  field_simp [hprod_ne, hgz]

/-- Argument principle on a circle: for entire `f` nonvanishing on `C(c, R)` (`R > 0`),
there exists a zero list `L` in `ball c R` such that `f z = 0 ↔ z ∈ L` on `ball c R` and
`∮ z in C(c, R), deriv f z / f z = 2 * π * I * L.length`. -/
private theorem circleIntegral_logDeriv_eq_card {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hsph : ∀ z ∈ Metric.sphere c R, f z ≠ 0) :
    ∃ L : List ℂ,
      (∀ w ∈ L, w ∈ Metric.ball c R) ∧
      (∀ z ∈ Metric.ball c R, f z = 0 ↔ z ∈ L) ∧
      (∮ z in C(c, R), deriv f z / f z) = (2 * Real.pi * I) * (L.length : ℂ) := by
  have hne : ∃ z₀ : ℂ, f z₀ ≠ 0 := by
    refine ⟨c + R, hsph (c + R) ?_⟩
    simp [abs_of_pos hR]
  obtain ⟨L, g, hLK, hg, hgK, hfac⟩ := factor_zeros_compact hf (isCompact_closedBall c R) hne
  have hLball : ∀ w ∈ L, w ∈ Metric.ball c R := by
    intro w hw
    have hcl := hLK w hw
    have hfw : f w = 0 := by
      rw [hfac w]
      have h0 : (L.map (fun u => w - u)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨w, hw, sub_self w⟩)
      rw [h0, zero_mul]
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hcl
    exact lt_of_le_of_ne hcl (fun h => hsph w (Metric.mem_sphere.2 h) hfw)
  refine ⟨L, hLball, ?_, ?_⟩
  · intro z hz
    rw [hfac z]
    have hgz : g z ≠ 0 := hgK z (Metric.ball_subset_closedBall hz)
    simp only [mul_eq_zero, hgz, or_false, List.prod_eq_zero_iff, List.mem_map]
    constructor
    · rintro ⟨w, hw, hsub⟩
      rwa [sub_eq_zero.mp hsub]
    · intro hzL
      exact ⟨z, hzL, sub_self z⟩
  · have hcongr : Set.EqOn (fun z => deriv f z / f z)
        (fun z => (L.map (fun w => (z - w)⁻¹)).sum + deriv g z / g z) (Metric.sphere c R) :=
      fun z hz => deriv_div_factored hg hfac (hsph z hz)
    rw [circleIntegral.integral_congr hR.le hcongr]
    have hdg_diff : DifferentiableOn ℂ (fun z => deriv g z / g z) (Metric.closedBall c R) := by
      intro z hz
      have hdg : DifferentiableAt ℂ (deriv g) z :=
        ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hg.differentiableOn).deriv
          z (Set.mem_univ z) |>.differentiableAt
      exact (hdg.div (hg z) (hgK z hz)).differentiableWithinAt
    have hint_g : CircleIntegrable (fun z => deriv g z / g z) c R :=
      (hdg_diff.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hR.le
    have hint_w : ∀ w ∈ L, CircleIntegrable (fun z => (z - w)⁻¹) c R := by
      intro w hw
      have hcont : ContinuousOn (fun z : ℂ => (z - w)⁻¹) (Metric.sphere c R) := by
        refine continuousOn_id.sub continuousOn_const |>.inv₀ ?_
        intro z hz hsub
        have := sub_eq_zero.mp hsub
        subst this
        have h1 := Metric.mem_sphere.mp hz
        have h2 := Metric.mem_ball.mp (hLball z hw)
        linarith
      exact hcont.circleIntegrable hR.le
    have hint_sum_all : ∀ M : List ℂ, (∀ w ∈ M, w ∈ Metric.ball c R) →
        CircleIntegrable (fun z => (M.map (fun w => (z - w)⁻¹)).sum) c R := by
      intro M
      induction M with
      | nil => intro _; simp [circleIntegrable_const]
      | cons a N ih =>
        intro hN
        simp only [List.map_cons, List.sum_cons]
        have ha_int : CircleIntegrable (fun z => (z - a)⁻¹) c R := by
          have hcont : ContinuousOn (fun z : ℂ => (z - a)⁻¹) (Metric.sphere c R) := by
            refine continuousOn_id.sub continuousOn_const |>.inv₀ ?_
            intro z hz hsub
            have := sub_eq_zero.mp hsub; subst this
            have h1 := Metric.mem_sphere.mp hz
            have h2 := Metric.mem_ball.mp (hN z (List.mem_cons_self ..))
            linarith
          exact hcont.circleIntegrable hR.le
        exact ha_int.add (ih fun w hw => hN w (List.mem_cons_of_mem a hw))
    rw [circleIntegral.integral_add (hint_sum_all L hLball) hint_g]
    have hg_zero : (∮ z in C(c, R), deriv g z / g z) = 0 := by
      apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le Set.countable_empty
        hdg_diff.continuousOn
      intro z ⟨hz, _⟩
      exact hdg_diff.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz)
    rw [hg_zero, add_zero]
    clear hcongr hfac hne hLK hg hgK hdg_diff hint_g hsph hf hg_zero hint_w
    induction L with
    | nil => simp [circleIntegral]
    | cons a M ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha_ball := hLball a (List.mem_cons_self ..)
      have ha_int : CircleIntegrable (fun z => (z - a)⁻¹) c R := by
        simpa using hint_sum_all [a] (by simpa using ha_ball)
      have hM_ball : ∀ w ∈ M, w ∈ Metric.ball c R := fun w hw => hLball w (List.mem_cons_of_mem a hw)
      rw [circleIntegral.integral_add ha_int (hint_sum_all M hM_ball),
        circleIntegral.integral_sub_inv_of_mem_ball ha_ball,
        ih hM_ball]
      ring

/-- If `Re (f z / g z) > 0` on the circle `C(c, R)`, then `f` and `g` have the same logarithmic
derivative integral around `C(c, R)`. -/
private theorem circleIntegral_logDeriv_eq_of_re_pos {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ z ∈ Metric.sphere c R, DifferentiableAt ℂ f z)
    (hg : ∀ z ∈ Metric.sphere c R, DifferentiableAt ℂ g z)
    (hfc : ContinuousOn (deriv f) (Metric.sphere c R))
    (hgc : ContinuousOn (deriv g) (Metric.sphere c R))
    (hre : ∀ z ∈ Metric.sphere c R, 0 < (f z / g z).re) :
    (∮ z in C(c, R), deriv f z / f z) = ∮ z in C(c, R), deriv g z / g z := by
  have hfg_ne : ∀ z ∈ Metric.sphere c R, f z ≠ 0 ∧ g z ≠ 0 := by
    intro z hz
    have hp := hre z hz
    have hdiv : f z / g z ≠ 0 := fun h0 => by simp [h0] at hp
    exact ⟨fun h0 => hdiv (by simp [h0]), fun h0 => hdiv (by simp [h0])⟩
  let h : ℂ → ℂ := fun z => f z / g z
  let γ : ℝ → ℂ := fun θ => circleMap c R θ
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ Metric.sphere c R := fun θ =>
    circleMap_mem_sphere c hR.le θ
  have h_deriv : ∀ θ : ℝ, HasDerivAt (fun t => Complex.log (h (γ t)))
      ((deriv f (γ θ) / f (γ θ) - deriv g (γ θ) / g (γ θ)) * deriv γ θ) θ := by
    intro θ
    have hz := hγ_mem θ
    have ⟨hfz, hgz⟩ := hfg_ne (γ θ) hz
    have hlog : HasDerivAt Complex.log (h (γ θ))⁻¹ (h (γ θ)) :=
      Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.2 (Or.inl (hre (γ θ) hz)))
    have hh : HasDerivAt h ((deriv f (γ θ) * g (γ θ) - f (γ θ) * deriv g (γ θ)) / (g (γ θ)) ^ 2) (γ θ) :=
      (hf (γ θ) hz).hasDerivAt.div (hg (γ θ) hz).hasDerivAt hgz
    have hγd : HasDerivAt γ (deriv γ θ) θ := (hasDerivAt_circleMap c R θ).deriv ▸ hasDerivAt_circleMap c R θ
    have h2 := (hlog.comp (γ θ) hh).scomp θ hγd
    refine h2.congr_deriv ?_
    dsimp [h]
    field_simp [hfz, hgz]
  have hf_int : CircleIntegrable (fun z => deriv f z / f z) c R := by
    have hcf : ContinuousOn f (Metric.sphere c R) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
    exact (hfc.div hcf (fun z hz => (hfg_ne z hz).1)).circleIntegrable hR.le
  have hg_int : CircleIntegrable (fun z => deriv g z / g z) c R := by
    have hcg : ContinuousOn g (Metric.sphere c R) := fun z hz => (hg z hz).continuousAt.continuousWithinAt
    exact (hgc.div hcg (fun z hz => (hfg_ne z hz).2)).circleIntegrable hR.le
  have hsub : (∮ z in C(c, R), deriv f z / f z) - (∮ z in C(c, R), deriv g z / g z) = 0 := by
    rw [← circleIntegral.integral_sub hf_int hg_int]
    change ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv γ θ • (deriv f (γ θ) / f (γ θ) - deriv g (γ θ) / g (γ θ)) = 0
    have heq : (fun θ : ℝ => deriv γ θ • (deriv f (γ θ) / f (γ θ) - deriv g (γ θ) / g (γ θ))) =
        (fun θ : ℝ => (deriv f (γ θ) / f (γ θ) - deriv g (γ θ) / g (γ θ)) * deriv γ θ) := by
      ext θ; rw [smul_eq_mul, mul_comm]
    rw [heq]
    have hint : IntervalIntegrable
        (fun θ : ℝ => (deriv f (γ θ) / f (γ θ) - deriv g (γ θ) / g (γ θ)) * deriv γ θ)
        volume 0 (2 * Real.pi) := by
      have hcf : ContinuousOn f (Metric.sphere c R) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
      have hcg : ContinuousOn g (Metric.sphere c R) := fun z hz => (hg z hz).continuousAt.continuousWithinAt
      have hcont_diff : ContinuousOn (fun z => deriv f z / f z - deriv g z / g z) (Metric.sphere c R) :=
        (hfc.div hcf (fun z hz => (hfg_ne z hz).1)).sub (hgc.div hcg (fun z hz => (hfg_ne z hz).2))
      have hcont_γ : Continuous γ := continuous_circleMap c R
      have hcont_dγ : Continuous (deriv γ) := by
        have hEq : deriv γ = fun θ => circleMap 0 R θ * I := funext fun θ => (hasDerivAt_circleMap c R θ).deriv
        rw [hEq]
        exact (continuous_circleMap 0 R).mul continuous_const
      exact ((hcont_diff.comp hcont_γ.continuousOn (fun θ _ => hγ_mem θ)).mul hcont_dγ.continuousOn).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h_deriv θ) hint]
    have hper : γ (2 * Real.pi) = γ 0 := by simp [γ, circleMap]
    rw [hper, sub_self]
  exact sub_eq_zero.mp hsub

/-- Boundary integral of `f` counterclockwise around the rectangle `[a, b] × [c, d]`. -/
private noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  ((∫ x : ℝ in a..b, f (↑x + ↑c * I)) - (∫ x : ℝ in a..b, f (↑x + ↑d * I))) +
    I * (∫ y : ℝ in c..d, f (↑b + ↑y * I)) -
    I * (∫ y : ℝ in c..d, f (↑a + ↑y * I))

private lemma log_sub_log_neg_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    Complex.log u - Complex.log (-u) = Real.pi * I := by
  have hne : u ≠ 0 := fun h => by simp [h] at hu
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu]
  push_cast
  ring

private lemma log_sub_log_neg_of_im_neg {u : ℂ} (hu : u.im < 0) :
    Complex.log u - Complex.log (-u) = -(Real.pi * I) := by
  have hne : u ≠ 0 := fun h => by simp [h] at hu
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hu]
  push_cast
  ring

/-- Cauchy integral of `(z - w)⁻¹` around the boundary of a rectangle containing `w` strictly
in its interior equals `2 * π * I`. -/
private theorem rectBoundaryIntegral_sub_inv {a b c d : ℝ} {w : ℂ}
    (ha : a < w.re) (hb : w.re < b) (hc : c < w.im) (hd : w.im < d) :
    rectBoundaryIntegral (fun z => (z - w)⁻¹) a b c d = 2 * Real.pi * I := by
  unfold rectBoundaryIntegral
  -- Bottom edge - y = c, Im(z - w) = c - w.im < 0, so z - w ∈ slitPlane
  have hbot : (∫ x : ℝ in a..b, (↑x + ↑c * I - w)⁻¹) =
      Complex.log (↑b + ↑c * I - w) - Complex.log (↑a + ↑c * I - w) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have hslit : (↑x + ↑c * I - w) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.2 (Or.inr (by simp; linarith))
      have h1 : HasDerivAt (fun t : ℝ => (↑t : ℂ) + ↑c * I - w) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (↑c * I) |>.sub_const w
      exact (HasDerivAt.scomp x (Complex.hasDerivAt_log hslit) h1).congr_deriv (by simp)
    · apply ContinuousOn.intervalIntegrable
      refine (Complex.continuous_ofReal.add continuous_const |>.sub continuous_const).continuousOn.inv₀ ?_
      intro x _ h0
      have := congrArg Complex.im h0
      simp at this; linarith
  -- Top edge - y = d, Im(z - w) = d - w.im > 0, so z - w ∈ slitPlane
  have htop : (∫ x : ℝ in a..b, (↑x + ↑d * I - w)⁻¹) =
      Complex.log (↑b + ↑d * I - w) - Complex.log (↑a + ↑d * I - w) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have hslit : (↑x + ↑d * I - w) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.2 (Or.inr (by simp; linarith))
      have h1 : HasDerivAt (fun t : ℝ => (↑t : ℂ) + ↑d * I - w) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (↑d * I) |>.sub_const w
      exact (HasDerivAt.scomp x (Complex.hasDerivAt_log hslit) h1).congr_deriv (by simp)
    · apply ContinuousOn.intervalIntegrable
      refine (Complex.continuous_ofReal.add continuous_const |>.sub continuous_const).continuousOn.inv₀ ?_
      intro x _ h0
      have := congrArg Complex.im h0
      simp at this; linarith
  -- Right edge - x = b, Re(z - w) = b - w.re > 0, so z - w ∈ slitPlane
  have hright : I * (∫ y : ℝ in c..d, (↑b + ↑y * I - w)⁻¹) =
      Complex.log (↑b + ↑d * I - w) - Complex.log (↑b + ↑c * I - w) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      have hslit : (↑b + ↑y * I - w) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
      have h1 : HasDerivAt (fun t : ℝ => (↑b : ℂ) + (↑t : ℂ) * I - w) I y := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (↑b : ℂ) |>.sub_const w
        simpa using this
      have h2 := HasDerivAt.scomp y (Complex.hasDerivAt_log hslit) h1
      exact h2.congr_deriv (by simp [smul_eq_mul])
    · apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const) |>.sub continuous_const).continuousOn.inv₀ ?_)
      intro y _ h0
      have := congrArg Complex.re h0
      simp at this; linarith
  -- Left edge - x = a, Re(-(z - w)) = w.re - a > 0, so -(z - w) ∈ slitPlane
  have hleft : I * (∫ y : ℝ in c..d, (↑a + ↑y * I - w)⁻¹) =
      Complex.log (-(↑a + ↑d * I - w)) - Complex.log (-(↑a + ↑c * I - w)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      have hslit : -(↑a + ↑y * I - w) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
      have h1 : HasDerivAt (fun t : ℝ => -((↑a : ℂ) + (↑t : ℂ) * I - w)) (-I) y := by
        have h0 := (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (↑a : ℂ) |>.sub_const w).neg
        exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
          |>.congr_deriv (by simp)
      have h2 := HasDerivAt.scomp y (Complex.hasDerivAt_log hslit) h1
      exact h2.congr_deriv (by simp only [smul_eq_mul, inv_neg, neg_mul_neg])
    · apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const) |>.sub continuous_const).continuousOn.inv₀ ?_)
      intro y _ h0
      have := congrArg Complex.re h0
      simp at this; linarith
  rw [hbot, htop, hright, hleft]
  have hu1 : Complex.log (↑a + ↑d * I - w) - Complex.log (-(↑a + ↑d * I - w)) = Real.pi * I :=
    log_sub_log_neg_of_im_pos (by simp; linarith)
  have hu2 : Complex.log (↑a + ↑c * I - w) - Complex.log (-(↑a + ↑c * I - w)) = -(Real.pi * I) :=
    log_sub_log_neg_of_im_neg (by simp; linarith)
  linear_combination hu1 - hu2

/-- Argument principle on a rectangle `[a, b] × [c, d]`: for entire `f` nonvanishing on the
boundary, `rectBoundaryIntegral (deriv f / f) a b c d = 2 * π * I * L.length`, where `L` lists
the zeros of `f` in `(a, b) × (c, d)`. -/
private theorem rectBoundaryIntegral_logDeriv_eq_card {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hbdy : ∀ z : ℂ, z ∈ Set.Icc a b ×ℂ Set.Icc c d →
      (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) → f z ≠ 0) :
    ∃ L : List ℂ,
      (∀ w ∈ L, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d) ∧
      (∀ z : ℂ, z ∈ Set.Icc a b ×ℂ Set.Icc c d → (f z = 0 ↔ z ∈ L)) ∧
      rectBoundaryIntegral (fun z => deriv f z / f z) a b c d = (2 * Real.pi * I) * (L.length : ℂ) := by
  let K : Set ℂ := Set.Icc a b ×ℂ Set.Icc c d
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hne : ∃ z₀ : ℂ, f z₀ ≠ 0 := by
    refine ⟨↑a + ↑c * I, hbdy (↑a + ↑c * I) ?_ (Or.inl (by simp))⟩
    exact ⟨by simp [hab.le], by simp [hcd.le]⟩
  obtain ⟨L, g, hLK, hg, hgK, hfac⟩ := factor_zeros_compact hf hK hne
  have hLint : ∀ w ∈ L, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d := by
    intro w hw
    have hcl := hLK w hw
    have hfw : f w = 0 := by
      rw [hfac w]
      have h0 : (L.map (fun u => w - u)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨w, hw, sub_self w⟩)
      rw [h0, zero_mul]
    have h1 := hcl.1; have h2 := hcl.2
    refine ⟨lt_of_le_of_ne h1.1 (fun h => hbdy w hcl (Or.inl h.symm) hfw),
      lt_of_le_of_ne h1.2 (fun h => hbdy w hcl (Or.inr (Or.inl h)) hfw),
      lt_of_le_of_ne h2.1 (fun h => hbdy w hcl (Or.inr (Or.inr (Or.inl h.symm))) hfw),
      lt_of_le_of_ne h2.2 (fun h => hbdy w hcl (Or.inr (Or.inr (Or.inr h))) hfw)⟩
  refine ⟨L, hLint, ?_, ?_⟩
  · intro z hz
    rw [hfac z]
    have hgz : g z ≠ 0 := hgK z hz
    simp only [mul_eq_zero, hgz, or_false, List.prod_eq_zero_iff, List.mem_map]
    constructor
    · rintro ⟨w, hw, hsub⟩; rwa [sub_eq_zero.mp hsub]
    · intro hzL; exact ⟨z, hzL, sub_self z⟩
  · -- Replace integrand on the 4 edges using deriv_div_factored
    have hdg_diff : DifferentiableOn ℂ (fun z => deriv g z / g z) K := by
      intro z hz
      have hdg : DifferentiableAt ℂ (deriv g) z :=
        ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hg.differentiableOn).deriv
          z (Set.mem_univ z) |>.differentiableAt
      exact (hdg.div (hg z) (hgK z hz)).differentiableWithinAt
    have hg_zero : rectBoundaryIntegral (fun z => deriv g z / g z) a b c d = 0 := by
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (fun z => deriv g z / g z) (↑a + ↑c * I) (↑b + ↑d * I) (by
          simpa [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le, K] using hdg_diff)
      simpa [rectBoundaryIntegral, smul_eq_mul] using hrect
    -- Define edge-integral equality and linearity
    let F : ℂ → ℂ := fun z => (L.map (fun w => (z - w)⁻¹)).sum + deriv g z / g z
    have hedge : rectBoundaryIntegral (fun z => deriv f z / f z) a b c d =
        rectBoundaryIntegral F a b c d := by
      unfold rectBoundaryIntegral
      have hbot : (∫ x : ℝ in a..b, deriv f (↑x + ↑c * I) / f (↑x + ↑c * I)) =
          ∫ x : ℝ in a..b, F (↑x + ↑c * I) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hab.le] at hx
        exact deriv_div_factored hg hfac (hbdy _ ⟨by simpa using hx, by simp [hcd.le]⟩ (Or.inr (Or.inr (Or.inl (by simp)))))
      have htop : (∫ x : ℝ in a..b, deriv f (↑x + ↑d * I) / f (↑x + ↑d * I)) =
          ∫ x : ℝ in a..b, F (↑x + ↑d * I) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hab.le] at hx
        exact deriv_div_factored hg hfac (hbdy _ ⟨by simpa using hx, by simp [hcd.le]⟩ (Or.inr (Or.inr (Or.inr (by simp)))))
      have hright : (∫ y : ℝ in c..d, deriv f (↑b + ↑y * I) / f (↑b + ↑y * I)) =
          ∫ y : ℝ in c..d, F (↑b + ↑y * I) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hcd.le] at hy
        exact deriv_div_factored hg hfac (hbdy _ ⟨by simp [hab.le], by simpa using hy⟩ (Or.inr (Or.inl (by simp))))
      have hleft : (∫ y : ℝ in c..d, deriv f (↑a + ↑y * I) / f (↑a + ↑y * I)) =
          ∫ y : ℝ in c..d, F (↑a + ↑y * I) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hcd.le] at hy
        exact deriv_div_factored hg hfac (hbdy _ ⟨by simp [hab.le], by simpa using hy⟩ (Or.inl (by simp)))
      rw [hbot, htop, hright, hleft]
    rw [hedge]
    -- Helper - linearity of rectBoundaryIntegral for functions continuous on boundary edges
    have rect_add : ∀ (p q : ℂ → ℂ),
        ContinuousOn p {z ∈ K | z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d} →
        ContinuousOn q {z ∈ K | z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d} →
        rectBoundaryIntegral (fun z => p z + q z) a b c d =
          rectBoundaryIntegral p a b c d + rectBoundaryIntegral q a b c d := by
      intro p q hp hq
      have hcont_h : ∀ (r : ℂ → ℂ) (y₀ : ℝ), (y₀ = c ∨ y₀ = d) →
          ContinuousOn r {z ∈ K | z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d} →
          IntervalIntegrable (fun x : ℝ => r (↑x + ↑y₀ * I)) volume a b := by
        intro r y₀ hy₀ hr
        apply ContinuousOn.intervalIntegrable
        refine hr.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
        intro x hx
        rw [Set.uIcc_of_le hab.le] at hx
        refine ⟨⟨by simpa using hx, by rcases hy₀ with rfl | rfl <;> simp [hcd.le]⟩, ?_⟩
        rcases hy₀ with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (by simp)))
        · exact Or.inr (Or.inr (Or.inr (by simp)))
      have hcont_v : ∀ (r : ℂ → ℂ) (x₀ : ℝ), (x₀ = a ∨ x₀ = b) →
          ContinuousOn r {z ∈ K | z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d} →
          IntervalIntegrable (fun y : ℝ => r (↑x₀ + ↑y * I)) volume c d := by
        intro r x₀ hx₀ hr
        apply ContinuousOn.intervalIntegrable
        refine hr.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
        intro y hy
        rw [Set.uIcc_of_le hcd.le] at hy
        refine ⟨⟨by rcases hx₀ with rfl | rfl <;> simp [hab.le], by simpa using hy⟩, ?_⟩
        rcases hx₀ with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl (by simp))
      unfold rectBoundaryIntegral
      rw [intervalIntegral.integral_add (hcont_h p c (Or.inl rfl) hp) (hcont_h q c (Or.inl rfl) hq),
        intervalIntegral.integral_add (hcont_h p d (Or.inr rfl) hp) (hcont_h q d (Or.inr rfl) hq),
        intervalIntegral.integral_add (hcont_v p b (Or.inr rfl) hp) (hcont_v q b (Or.inr rfl) hq),
        intervalIntegral.integral_add (hcont_v p a (Or.inl rfl) hp) (hcont_v q a (Or.inl rfl) hq)]
      ring
    have hcont_w : ∀ w, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d →
        ContinuousOn (fun z : ℂ => (z - w)⁻¹) {z ∈ K | z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d} := by
      intro w ⟨hwa, hwb, hwc, hwd⟩
      refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
      intro z ⟨_, hb⟩ h0
      change z - w = 0 at h0
      have := sub_eq_zero.mp h0; subst this
      rcases hb with h | h | h | h <;> linarith
    have hcont_sum : ∀ M : List ℂ, (∀ w ∈ M, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d) →
        ContinuousOn (fun z : ℂ => (M.map (fun w => (z - w)⁻¹)).sum)
          {z ∈ K | z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d} := by
      intro M
      induction M with
      | nil => intro _; simpa using continuousOn_const
      | cons w M ih =>
        intro hM
        simp only [List.map_cons, List.sum_cons]
        exact (hcont_w w (hM w (List.mem_cons_self ..))).add
          (ih fun u hu => hM u (List.mem_cons_of_mem w hu))
    have hcont_g : ContinuousOn (fun z => deriv g z / g z)
        {z ∈ K | z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d} :=
      hdg_diff.continuousOn.mono (fun _ h => h.1)
    rw [rect_add _ _ (hcont_sum L hLint) hcont_g, hg_zero, add_zero]
    clear hedge F hcont_g hg_zero hdg_diff hg hgK hfac hne hLK hbdy hf
    induction L with
    | nil => simp [rectBoundaryIntegral]
    | cons w M ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hw := hLint w (List.mem_cons_self ..)
      have hM : ∀ u ∈ M, a < u.re ∧ u.re < b ∧ c < u.im ∧ u.im < d :=
        fun u hu => hLint u (List.mem_cons_of_mem w hu)
      rw [rect_add _ _ (hcont_w w hw) (hcont_sum M hM),
        rectBoundaryIntegral_sub_inv hw.1 hw.2.1 hw.2.2.1 hw.2.2.2, ih hM]
      ring



-- ============================================================================
-- Section 1b - Basic analytic properties of partialTheta
-- ============================================================================

private lemma partialTheta_conj (q : ℝ) (z : ℂ) :
    partialTheta q (starRingEnd ℂ z) = starRingEnd ℂ (partialTheta q z) := by
  unfold partialTheta
  rw [Complex.conj_tsum]
  refine tsum_congr fun j => ?_
  simp

private lemma partialTheta_real_eq (q x : ℝ) :
    partialTheta q (x : ℂ) = ((∑' j : ℕ, q ^ (j * (j + 1) / 2) * x ^ j : ℝ) : ℂ) := by
  unfold partialTheta
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  push_cast
  rfl

private lemma summable_deriv_term {q : ℝ} (hq : 0 < q) (hq' : q < 1) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun j : ℕ => q ^ (j * (j + 1) / 2) * (j : ℝ) * R ^ (j - 1)) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have h1 : Tendsto (fun n : ℕ => q ^ (n + 1) * R) atTop (nhds 0) := by
    simpa [pow_succ, mul_assoc] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const (q * R)
  filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnonneg : ∀ m : ℕ, 0 ≤ q ^ (m * (m + 1) / 2) * (m : ℝ) * R ^ (m - 1) := by
    intro m; positivity
  rw [Real.norm_of_nonneg (hnonneg (n + 1)), Real.norm_of_nonneg (hnonneg n)]
  have htri := triangle_succ n
  have hsub : n + 1 - 1 = n := by omega
  have hsub' : n = (n - 1) + 1 := by omega
  rw [htri, pow_add, hsub]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hratio : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast; linarith
  have hRpow : R ^ n = R ^ (n - 1) * R := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  rw [hRpow]
  have hfac : q ^ (n * (n + 1) / 2) * q ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * (R ^ (n - 1) * R) =
      (q ^ (n * (n + 1) / 2) * R ^ (n - 1)) * (((n + 1 : ℕ) : ℝ) * (q ^ (n + 1) * R)) := by ring
  rw [hfac]
  have hstep : ((n + 1 : ℕ) : ℝ) * (q ^ (n + 1) * R) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    have hmul : ((n + 1 : ℕ) : ℝ) * (q ^ (n + 1) * R) ≤ (2 * (n : ℝ)) * (1 / 4 : ℝ) :=
      mul_le_mul hratio hn.le (by positivity) (by positivity)
    linarith
  have hbase : 0 ≤ q ^ (n * (n + 1) / 2) * R ^ (n - 1) := by positivity
  calc
    (q ^ (n * (n + 1) / 2) * R ^ (n - 1)) * (((n + 1 : ℕ) : ℝ) * (q ^ (n + 1) * R))
      ≤ (q ^ (n * (n + 1) / 2) * R ^ (n - 1)) * ((1 / 2 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep hbase
    _ = 1 / 2 * (q ^ (n * (n + 1) / 2) * (n : ℝ) * R ^ (n - 1)) := by ring

private lemma hasDerivAt_partialTheta {q : ℝ} (hq : 0 < q) (hq' : q < 1) (z : ℂ) :
    HasDerivAt (partialTheta q)
      (∑' j : ℕ, (q : ℂ) ^ (j * (j + 1) / 2) * ((j : ℂ) * z ^ (j - 1))) z := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hopen : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have hconn : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, R]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, hR]
  have hderiv : ∀ (j : ℕ), ∀ w ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt (fun x : ℂ => (q : ℂ) ^ (j * (j + 1) / 2) * x ^ j)
        ((q : ℂ) ^ (j * (j + 1) / 2) * ((j : ℂ) * w ^ (j - 1))) w := by
    intro j w _
    exact (hasDerivAt_pow j w).const_mul _
  have hbound : ∀ (j : ℕ), ∀ w ∈ Metric.ball (0 : ℂ) R,
      ‖(q : ℂ) ^ (j * (j + 1) / 2) * ((j : ℂ) * w ^ (j - 1))‖ ≤
        q ^ (j * (j + 1) / 2) * (j : ℝ) * R ^ (j - 1) := by
    intro j w hw
    have hwR : ‖w‖ ≤ R := (by simpa [Metric.mem_ball] using hw : ‖w‖ < R).le
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.le,
      Complex.norm_natCast]
    have : ‖w‖ ^ (j - 1) ≤ R ^ (j - 1) := pow_le_pow_left₀ (norm_nonneg w) hwR _
    have hmul := mul_le_mul_of_nonneg_left this (show 0 ≤ (j : ℝ) by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ q ^ (j * (j + 1) / 2) by positivity)
    linarith
  exact hasDerivAt_tsum_of_isPreconnected (summable_deriv_term hq hq' R hR.le) hopen hconn
    hderiv hbound h0_mem (summable_term hq hq' 0) hz_mem

private lemma differentiable_partialTheta {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Differentiable ℂ (partialTheta q) :=
  fun z => (hasDerivAt_partialTheta hq hq' z).differentiableAt

-- ============================================================================
-- Section 3 - Theorem 3 (all nonreal zeros have ‖z‖ < 49.8)
-- ============================================================================

/-- On the circle `‖z‖ = q ^ (-(m + 1/2))`, for `q ≤ 1/5` and any `m : ℕ`,
`Re (partialTheta q z / z ^ m) > 0`. -/
private lemma re_div_pow_pos_small_q {q : ℝ} (hq : 0 < q) (hq5 : q ≤ 1 / 5) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ = q ^ (-(m : ℝ) - 1 / 2)) :
    0 < (partialTheta q z / z ^ m).re := by
  have hq' : q < 1 := by linarith
  have hR_pos : 0 < ‖z‖ := by rw [hz]; exact Real.rpow_pos_of_pos hq _
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hR_pos
  have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz_ne
  -- Factor out the m-th term q^{m(m+1)/2} z^m!
  let c : ℝ := q ^ (m * (m + 1) / 2)
  have hc_pos : 0 < c := pow_pos hq _
  -- Show ‖partialTheta q z / (c * z^m) - 1‖ < 1!
  have hsum : Summable (fun j : ℕ => term q z j / ((c : ℂ) * z ^ m)) :=
    (summable_term hq hq' z).div_const _
  have hratio_eq : partialTheta q z / ((c : ℂ) * z ^ m) =
      ∑' j : ℕ, term q z j / ((c : ℂ) * z ^ m) := by
    unfold partialTheta
    rw [tsum_div_const]
    rfl
  have hterm_m : term q z m / ((c : ℂ) * z ^ m) = 1 := by
    simp only [term, c, Complex.ofReal_pow]
    exact div_self (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq.ne')) hzm_ne)
  -- Norm of each j-th term divided by (c * z^m) is q ^ ((j - m)^2 / 2)!
  have hnorm_j : ∀ j : ℕ,
      ‖term q z j / ((c : ℂ) * z ^ m)‖ = q ^ ((((j : ℝ) - (m : ℝ)) ^ 2) / 2) := by
    intro j
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, norm_pow,
      term, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq.le, hz]
    dsimp [c]
    rw [← Real.rpow_natCast q (j * (j + 1) / 2), ← Real.rpow_natCast q (m * (m + 1) / 2),
      ← Real.rpow_natCast (q ^ _) j, ← Real.rpow_natCast (q ^ _) m,
      ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le,
      ← Real.rpow_add hq, ← Real.rpow_add hq, ← Real.rpow_sub hq]
    congr 1
    have hj2 : (2 : ℝ) * ((j * (j + 1) / 2 : ℕ) : ℝ) = (j : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast triangle_twice j
    have hm2 : (2 : ℝ) * ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
      exact_mod_cast triangle_twice m
    linarith
  -- Bound ∑_{k ≥ 1} q^{k^2/2} ≤ q^{1/2} + q^2 / (1 - q^2) < 1/2 for q ≤ 1/5!
  have hq_sqrt : q ^ (1 / 2 : ℝ) ≤ 45 / 100 := by
    have h1 : (q ^ (1 / 2 : ℝ)) ^ 2 = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
    nlinarith [Real.rpow_nonneg hq.le (1 / 2 : ℝ)]
  have htail_half : ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) ^ 2 / 2) < 1 / 2 := by
    have hdom : ∀ k : ℕ, q ^ (((k + 2 : ℕ) : ℝ) ^ 2 / 2) ≤ q ^ 2 * (q ^ 2) ^ k := by
      intro k
      rw [← pow_succ', ← pow_mul, ← Real.rpow_natCast q (2 * (k + 1))]
      refine Real.rpow_le_rpow_of_exponent_ge hq hq'.le ?_
      push_cast
      nlinarith
    have hs_tail : Summable (fun k : ℕ => q ^ (((k + 2 : ℕ) : ℝ) ^ 2 / 2)) := by
      refine ((summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left (q ^ 2)).of_nonneg_of_le
        (fun k => Real.rpow_nonneg hq.le _) hdom
    have hs_all : Summable (fun k : ℕ => q ^ (((k + 1 : ℕ) : ℝ) ^ 2 / 2)) :=
      (summable_nat_add_iff 1).1 (hs_tail.congr fun k => by congr 1)
    rw [hs_all.tsum_eq_zero_add]
    have h0 : q ^ (((0 + 1 : ℕ) : ℝ) ^ 2 / 2) = q ^ (1 / 2 : ℝ) := by norm_num
    rw [h0]
    have hbound_tail : ∑' k : ℕ, q ^ (((k + 2 : ℕ) : ℝ) ^ 2 / 2) ≤ q ^ 2 * (1 - q ^ 2)⁻¹ := by
      have hgeo := (summable_geometric_of_lt_one (by positivity : 0 ≤ q ^ 2) (by nlinarith)).mul_left (q ^ 2)
      have hle := hs_tail.tsum_le_tsum hdom hgeo
      rwa [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by nlinarith)] at hle
    have hq2 : q ^ 2 * (1 - q ^ 2)⁻¹ ≤ 1 / 24 := by
      have hpos : 0 < 1 - q ^ 2 := by nlinarith
      rw [mul_inv_le_iff₀ hpos]
      nlinarith
    have hstep : ∑' k : ℕ, q ^ (((k + 1 + 1 : ℕ) : ℝ) ^ 2 / 2) ≤ 1 / 24 := by
      simpa [Nat.add_assoc] using hbound_tail.trans hq2
    linarith
  -- Compare ‖partialTheta q z / (c * z^m) - 1‖ with 2 * ∑_{k ≥ 1} q^{k^2/2} < 1!
  have hnorm_lt : ‖partialTheta q z / ((c : ℂ) * z ^ m) - 1‖ < 1 := by
    rw [hratio_eq]
    -- Split sum at m - term m equals 1, remaining terms have index j ≠ m
    let g : ℕ → ℂ := fun j => if j = m then 0 else term q z j / ((c : ℂ) * z ^ m)
    have hsum_g : Summable g := by
      refine hsum.norm.of_norm_bounded (f := g) ?_
      intro j
      dsimp [g]
      split_ifs
      · simp only [norm_zero]; exact norm_nonneg _
      · exact le_rfl
    have hdiff : (∑' j : ℕ, term q z j / ((c : ℂ) * z ^ m)) - 1 = ∑' j : ℕ, g j := by
      have hs_ite : Summable (fun j : ℕ => if j = m then term q z j / ((c : ℂ) * z ^ m) else 0) :=
        summable_of_ne_finset_zero (s := {m}) (fun j hj => if_neg (by simpa using hj))
      have h1 : (∑' j : ℕ, term q z j / ((c : ℂ) * z ^ m)) =
          (∑' j : ℕ, g j) + (∑' j : ℕ, if j = m then term q z j / ((c : ℂ) * z ^ m) else 0) := by
        rw [← hsum_g.tsum_add hs_ite]
        refine tsum_congr fun j => ?_
        dsimp [g]; split_ifs <;> simp
      rw [h1, tsum_ite_eq, hterm_m, add_sub_cancel_right]
    rw [hdiff]
    refine (norm_tsum_le_tsum_norm hsum_g.norm).trans_lt ?_
    -- Split ∑' j, ‖g j‖ into j < m and j ≥ m + 1
    have hsplit := hsum_g.norm.sum_add_tsum_nat_add (m + 1)
    rw [← hsplit]
    have hleft : ∑ j ∈ Finset.range (m + 1), ‖g j‖ ≤ ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) ^ 2 / 2) := by
      have hs_all : Summable (fun k : ℕ => q ^ (((k + 1 : ℕ) : ℝ) ^ 2 / 2)) := by
        refine (summable_nat_add_iff 1).1 ?_
        refine ((summable_geometric_of_lt_one (by positivity : 0 ≤ q ^ 2) (by nlinarith)).mul_left (q ^ 2)).of_nonneg_of_le
          (fun k => Real.rpow_nonneg hq.le _) (fun k => ?_)
        rw [← pow_succ', ← pow_mul, ← Real.rpow_natCast q (2 * (k + 1))]
        refine Real.rpow_le_rpow_of_exponent_ge hq hq'.le ?_
        push_cast; nlinarith
      rw [Finset.sum_range_succ, show ‖g m‖ = 0 by simp [g], add_zero]
      -- Reindex j ∈ range m via k = m - 1 - j ∈ range m
      have hreidx : ∑ j ∈ Finset.range m, ‖g j‖ = ∑ k ∈ Finset.range m, q ^ (((k + 1 : ℕ) : ℝ) ^ 2 / 2) := by
        rw [← Finset.sum_range_reflect (fun k => q ^ (((k + 1 : ℕ) : ℝ) ^ 2 / 2)) m]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hne : j ≠ m := hjm.ne
        simp only [g, hne, ↓reduceIte, hnorm_j]
        congr 1
        have hsub : ((m - 1 - j + 1 : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by
          have : m - 1 - j + 1 = m - j := by omega
          rw [this, Nat.cast_sub hjm.le]
        rw [hsub]; ring
      rw [hreidx]
      exact hs_all.sum_le_tsum (Finset.range m) (fun k _ => Real.rpow_nonneg hq.le _)
    have hright : (∑' k : ℕ, ‖g (k + (m + 1))‖) = ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) ^ 2 / 2) := by
      refine tsum_congr fun k => ?_
      have hne : k + (m + 1) ≠ m := by omega
      simp only [g, hne, ↓reduceIte, hnorm_j]
      congr 1
      push_cast; ring
    linarith
  have hre_div : 0 < (partialTheta q z / ((c : ℂ) * z ^ m)).re := by
    have h1 : 1 - (partialTheta q z / ((c : ℂ) * z ^ m)).re ≤
        ‖(1 : ℂ) - partialTheta q z / ((c : ℂ) * z ^ m)‖ := by
      simpa using Complex.re_le_norm ((1 : ℂ) - partialTheta q z / ((c : ℂ) * z ^ m))
    rw [norm_sub_rev] at h1
    linarith
  have hscale : partialTheta q z / z ^ m = (c : ℂ) * (partialTheta q z / ((c : ℂ) * z ^ m)) := by
    field_simp [Complex.ofReal_ne_zero.mpr hc_pos.ne', hzm_ne]
  rw [hscale, Complex.re_ofReal_mul]
  exact mul_pos hc_pos hre_div

/-- Elementary margin comparing the `n = 0` Poisson term against the tail `(R - 1)⁻¹`. -/
private lemma large_q_poisson_margin {a R : ℝ} {m : ℕ} (ha : 0 < a) (ha_ub : a ≤ Real.log 5)
    (hR_ge9 : (996 / 100 : ℝ) ≤ R) (ham_lb : Real.log (498 / 10) - 3 / 2 * a ≤ a * (m : ℝ)) :
    (R - 1)⁻¹ <
      Real.sqrt (2 * Real.pi / a) * Real.exp (((a * (m : ℝ)) ^ 2 - Real.pi ^ 2) / (2 * a)) := by
  have hlog498 : (3908 / 1000 : ℝ) < Real.log (498 / 10) := by
    have h50 : Real.log 50 = 2 * Real.log 5 + Real.log 2 := by
      rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      push_cast; ring
    have hdiff : Real.log 50 - Real.log (498 / 10) = Real.log (50 / (498 / 10)) :=
      (Real.log_div (by norm_num : (50 : ℝ) ≠ 0) (by norm_num : (498 / 10 : ℝ) ≠ 0)).symm
    have hle : Real.log (50 / (498 / 10)) ≤ 50 / (498 / 10) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith [Real.log_five_gt_d9, Real.log_two_gt_d9]
  have hpi_ub : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hpi_lb : 314 / 100 < Real.pi := by linarith [Real.pi_gt_d2]
  by_cases ha_small : a ≤ 1 / 2
  · have ham_gt_pi : Real.pi < a * (m : ℝ) := by linarith
    have hexp_ge1 : 1 ≤ Real.exp (((a * (m : ℝ)) ^ 2 - Real.pi ^ 2) / (2 * a)) := by
      rw [Real.one_le_exp_iff]
      apply div_nonneg _ (by positivity)
      nlinarith [Real.pi_pos]
    have hsqrt_gt1 : 1 < Real.sqrt (2 * Real.pi / a) := by
      rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ ha]
      linarith
    have hinv_lt1 : (R - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    nlinarith
  · push Not at ha_small
    have ha_ub' : a < 161 / 100 := by linarith [Real.log_five_lt_d9]
    have ham_pos : 0 ≤ Real.log (498 / 10) - 3 / 2 * a := by linarith
    have ham_sq : (Real.log (498 / 10) - 3 / 2 * a) ^ 2 ≤ (a * (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ ham_pos ham_lb 2
    have hquad : -(24 / 10 : ℝ) ≤ ((a * (m : ℝ)) ^ 2 - Real.pi ^ 2) / (2 * a) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * a)]
      have hq0 : (3908 / 1000 - 3 / 2 * a) ^ 2 ≤ (Real.log (498 / 10) - 3 / 2 * a) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hpi2 : Real.pi ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ Real.pi_pos.le hpi_ub.le 2
      nlinarith only [hq0, hpi2, ham_sq, sq_nonneg (a - 15387 / 10000)]
    have hexp_lb : (1 / 12 : ℝ) < Real.exp (-(24 / 10 : ℝ)) := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
      have he : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp (24 / 10 : ℝ) ^ 5 < (12 : ℝ) ^ 5 := by
        rw [← Real.exp_nat_mul]
        have h12 : (5 : ℕ) * (24 / 10 : ℝ) = (12 : ℕ) * (1 : ℝ) := by norm_num
        rw [h12, Real.exp_nat_mul]
        calc
          Real.exp 1 ^ 12 < (11 / 4 : ℝ) ^ 12 := by gcongr
          _ < (12 : ℝ) ^ 5 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow
    have hsqrt_lb : (19 / 10 : ℝ) < Real.sqrt (2 * Real.pi / a) := by
      rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ ha]
      linarith only [hpi_lb, ha_ub']
    have hinv_ub : (R - 1)⁻¹ ≤ 100 / 896 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hexp_ge : Real.exp (-(24 / 10 : ℝ)) ≤ Real.exp (((a * (m : ℝ)) ^ 2 - Real.pi ^ 2) / (2 * a)) :=
      Real.exp_le_exp.mpr hquad
    nlinarith only [hsqrt_lb, hexp_lb, hexp_ge, hinv_ub]

/-- On the circle `‖z‖ = q ^ (-(m + 1/2))`, for `1/5 ≤ q < 1` and `m : ℕ` with
`498 / 10 * q ≤ q ^ (-(m : ℝ) - 1/2)`, we have `Re (partialTheta q z / z ^ m) > 0`. -/
private lemma re_div_pow_pos_large_q {q : ℝ} (hq5 : 1 / 5 ≤ q) (hq' : q < 1) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ = q ^ (-(m : ℝ) - 1 / 2))
    (hR_lb : (498 / 10 : ℝ) * q ≤ q ^ (-(m : ℝ) - 1 / 2)) :
    0 < (partialTheta q z / z ^ m).re := by
  have hq : 0 < q := by linarith
  have hR_pos : 0 < ‖z‖ := by rw [hz]; exact Real.rpow_pos_of_pos hq _
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hR_pos
  have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz_ne
  let a : ℝ := -Real.log q
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq hq')
  have ha_ub : a ≤ Real.log 5 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 5) hq5
    rw [one_div, Real.log_inv] at h
    linarith
  have hR_ge9 : (996 / 100 : ℝ) ≤ ‖z‖ := by
    rw [hz]
    have : (498 / 10 : ℝ) * (1 / 5) ≤ (498 / 10 : ℝ) * q := by linarith
    linarith
  have hR_gt5 : 5 ≤ ‖z‖ := by linarith
  -- Express bilateral sum at z = R * exp (I * φ), φ = z.arg ∈ (-π, π]
  let φ : ℝ := z.arg
  have hφ : |φ| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * I) := (Complex.norm_mul_exp_arg_mul_I z).symm
  -- Show bilateral sum / z^m is REAL POSITIVE ≥ q^{-m^2/2} * sqrt(2π/a) * exp(-π^2/(2a))!
  let u : ℂ := Complex.log z - (a : ℂ) / 2
  have hpos_bilat : Summable (fun n : ℕ => bilateralTerm a u n) := by
    dsimp [a, u]
    simp_rw [bilateral_term_nonneg hq hz_ne]
    exact summable_term hq hq' z
  have hneg_bilat := bilateral_negative_bound ha hR_gt5
  -- Tighter bound on negative tail - ‖∑' n  - ℕ, bilateralTerm a u (-(n+1))‖ ≤ 1 / (‖z‖ - 1)
  have hG_bound : ‖∑' n : ℕ, bilateralTerm a u (-(n + 1))‖ ≤ (‖z‖ - 1)⁻¹ := by
    have hinv_lt : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hgeom : Summable (fun n : ℕ => bilateralTerm a u (-(n + 1))) ∧
        ‖∑' n : ℕ, bilateralTerm a u (-(n + 1))‖ ≤ ‖z‖⁻¹ * (1 - ‖z‖⁻¹)⁻¹ :=
      geometric_bound (C := ‖z‖⁻¹) (r := ‖z‖⁻¹) (by positivity) hinv_lt
        (f := fun n : ℕ => bilateralTerm a u (-(n + 1))) (by
          intro n
          have hcalc : ‖bilateralTerm a u (-(↑n + 1))‖ =
              Real.exp (-a / 2 * ((n : ℝ) + 1) * n - ((n : ℝ) + 1) * Real.log ‖z‖) := by
            dsimp [u]
            rw [bilateralTerm, Complex.norm_exp]
            push_cast
            simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.log_re]
            ring
          rw [hcalc, ← pow_succ']
          calc
            _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (-Real.log ‖z‖)) := by
              apply Real.exp_le_exp.mpr
              push_cast
              have hp := mul_nonneg (mul_nonneg ha.le (show 0 ≤ (n : ℝ) + 1 by positivity))
                (show 0 ≤ (n : ℝ) by positivity)
              nlinarith
            _ = Real.exp (-Real.log ‖z‖) ^ (n + 1) := Real.exp_nat_mul _ _
            _ = (‖z‖⁻¹) ^ (n + 1) := by rw [Real.exp_neg, Real.exp_log hR_pos])
    have hEq : ‖z‖⁻¹ * (1 - ‖z‖⁻¹)⁻¹ = (‖z‖ - 1)⁻¹ := by
      field_simp [hR_pos.ne', (show ‖z‖ - 1 ≠ 0 by linarith)]
    linarith [hgeom.2]
  -- Now apply Poisson summation to ∑' k  - ℤ, bilateralTerm a u k!
  -- Actually shift index k = m + j - bilateralTerm a u (m + j) / z^m =
  --   q^{m(m+1)/2} * (‖z‖)^0 * ... wait -
  -- Let's directly relate bilateralTerm a u (j + m) / z^m to exp(-a/2 * j^2 + i * j * φ) * q^{-m^2/2}!
  have hlogR : Real.log ‖z‖ = ((m : ℝ) + 1 / 2) * a := by
    rw [hz, Real.log_rpow hq]
    dsimp [a]; ring
  have hu_eq : u = (↑((m : ℝ) * a) : ℂ) + (φ : ℂ) * I := by
    apply Complex.ext
    · simp [u, φ, Complex.log_re, Complex.mul_re, hlogR]; ring
    · simp [u, φ, Complex.log_im, Complex.mul_im]
  let eφ : ℂ := Complex.exp ((m : ℂ) * ((φ : ℂ) * I))
  have hshift_term : ∀ j : ℤ,
      bilateralTerm a u (j + (m : ℤ)) / eφ =
        (Real.exp (a * (m : ℝ) ^ 2 / 2) : ℂ) *
          Complex.exp (-(a : ℂ) / 2 * (j : ℂ) ^ 2 + (φ : ℂ) * I * (j : ℂ)) := by
    intro j
    rw [bilateralTerm, hu_eq]
    dsimp [eφ]
    rw [← Complex.exp_sub, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- Sum over ℤ using Equiv.addRight (m  - ℤ) and Complex.tsum_exp_neg_quadratic!
  have hbilat_div : (∑' k : ℤ, bilateralTerm a u k) / eφ =
      (Real.exp (a * (m : ℝ) ^ 2 / 2) : ℂ) *
        (∑' j : ℤ, Complex.exp (-(a : ℂ) / 2 * (j : ℂ) ^ 2 + (φ : ℂ) * I * (j : ℂ))) := by
    rw [← tsum_div_const, ← (Equiv.addRight (m : ℤ)).tsum_eq]
    have hcongr : (fun j : ℤ => bilateralTerm a u (Equiv.addRight (m : ℤ) j) / eφ) =
        fun j : ℤ => (Real.exp (a * (m : ℝ) ^ 2 / 2) : ℂ) *
          Complex.exp (-(a : ℂ) / 2 * (j : ℂ) ^ 2 + (φ : ℂ) * I * (j : ℂ)) :=
      funext fun j => hshift_term j
    rw [hcongr, tsum_mul_left]
  -- Apply Complex.tsum_exp_neg_quadratic with t = a / (2π), v = φ / (2π)
  let t : ℝ := a / (2 * Real.pi)
  let v : ℝ := φ / (2 * Real.pi)
  have hπ := Real.pi_pos
  have ht : 0 < t := by dsimp [t]; positivity
  have hpois := Complex.tsum_exp_neg_quadratic (a := (t : ℂ)) (by simpa using ht) ((v : ℂ) * I)
  have hpois_lhs : ∀ j : ℤ,
      Complex.exp (-↑Real.pi * (t : ℂ) * (j : ℂ) ^ 2 + 2 * ↑Real.pi * ((v : ℂ) * I) * (j : ℂ)) =
        Complex.exp (-(a : ℂ) / 2 * (j : ℂ) ^ 2 + (φ : ℂ) * I * (j : ℂ)) := by
    intro j
    congr 1
    dsimp [t, v]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hπ.ne']
  have hpois_rhs : ∀ n : ℤ,
      Complex.exp (-↑Real.pi / (t : ℂ) * ((n : ℂ) + I * ((v : ℂ) * I)) ^ 2) =
        ((Real.exp (-((n : ℝ) - v) ^ 2 * (Real.pi / t)) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1
    have hI2 : I * ((v : ℂ) * I) = -(v : ℂ) := by
      calc I * ((v : ℂ) * I) = (v : ℂ) * (I * I) := by ring
        _ = -(v : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI2]
    push_cast
    ring
  simp_rw [hpois_lhs, hpois_rhs] at hpois
  -- Every term on RHS is real positive, and 1 / (t  - ℂ) ^ (1/2) = (1 / sqrt t  - ℝ)!
  have hsqrt_t : (1 : ℂ) / (t : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ht.le,
      ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv]
    congr 1
    dsimp [t]; field_simp [ha.ne', hπ.ne']
  -- Lower bound the real tsum by its n = 0 term!
  have hs_real : Summable (fun n : ℤ => Real.exp (-((n : ℝ) - v) ^ 2 * (Real.pi / t))) := by
    have aux : ∀ s : ℝ, Summable (fun n : ℕ => Real.exp (-((n : ℝ) + s) ^ 2 * (Real.pi / t))) := by
        intro s
        refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
        have hc : 0 < Real.pi / t := by positivity
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (|s| + 1 / (Real.pi / t) + 2))] with n hn
        have hn_ge : |s| + 1 / (Real.pi / t) + 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
          show (1 / 2 : ℝ) * Real.exp (-((n : ℝ) + s) ^ 2 * (Real.pi / t)) =
            Real.exp (-Real.log 2) * Real.exp (-((n : ℝ) + s) ^ 2 * (Real.pi / t)) by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hns : 1 + 1 / (Real.pi / t) ≤ (n : ℝ) + s := by linarith [neg_abs_le s]
        have hdiff : ((n + 1 : ℕ) : ℝ) + s = (n : ℝ) + s + 1 := by push_cast; ring
        rw [hdiff]
        have h1 : 1 ≤ ((n : ℝ) + s) * (Real.pi / t) := by
          have := mul_le_mul_of_nonneg_right hns hc.le
          have hcancel : (1 + 1 / (Real.pi / t)) * (Real.pi / t) = Real.pi / t + 1 := by field_simp [hc.ne']
          linarith
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨aux (-v), by
        have h2 := aux v
        refine h2.congr fun n => ?_
        congr 1; push_cast; ring⟩
  have htsum_ge0 : Real.exp (-(v ^ 2) * (Real.pi / t)) ≤
      ∑' n : ℤ, Real.exp (-((n : ℝ) - v) ^ 2 * (Real.pi / t)) := by
    have h0 := hs_real.le_tsum (0 : ℤ) (fun n _ => (Real.exp_pos _).le)
    simpa using h0
  -- So (∑' k  - ℤ, bilateralTerm a u k) / eφ is REAL and ≥ sqrt(2π/a) * exp((a^2*m^2 - π^2)/(2a))!
  have hbilat_re : Real.sqrt (2 * Real.pi / a) * Real.exp (((a * (m : ℝ)) ^ 2 - Real.pi ^ 2) / (2 * a)) ≤
      ((∑' k : ℤ, bilateralTerm a u k) / eφ).re := by
    rw [hbilat_div, hpois, hsqrt_t, ← Complex.ofReal_tsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    have hv2 : -(v ^ 2) * (Real.pi / t) ≥ -(Real.pi ^ 2 / (2 * a)) := by
      have hv_le : |v| ≤ 1 / 2 := by
        dsimp [v]
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        exact (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2 (by linarith)
      have hvsq : v ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hv_le 2
      have hEq : (1 / 2 : ℝ) ^ 2 * (Real.pi / t) = Real.pi ^ 2 / (2 * a) := by
        dsimp [t]; field_simp [ha.ne', hπ.ne']
      have := mul_le_mul_of_nonneg_right hvsq (by positivity : 0 ≤ Real.pi / t)
      linarith
    have hexp_ge : Real.exp (-(Real.pi ^ 2 / (2 * a))) ≤
        ∑' n : ℤ, Real.exp (-((n : ℝ) - v) ^ 2 * (Real.pi / t)) :=
      (Real.exp_le_exp.mpr hv2).trans htsum_ge0
    have hmul := mul_le_mul_of_nonneg_left hexp_ge
      (show 0 ≤ Real.exp (a * (m : ℝ) ^ 2 / 2) * Real.sqrt (2 * Real.pi / a) by positivity)
    have hcomb : Real.exp (a * (m : ℝ) ^ 2 / 2) * Real.sqrt (2 * Real.pi / a) *
        Real.exp (-(Real.pi ^ 2 / (2 * a))) =
        Real.sqrt (2 * Real.pi / a) * Real.exp (((a * (m : ℝ)) ^ 2 - Real.pi ^ 2) / (2 * a)) := by
      rw [mul_comm (Real.exp (a * (m : ℝ) ^ 2 / 2)), mul_assoc, ← Real.exp_add]
      congr 2; field_simp [ha.ne']; ring
    linarith
  -- Now compare with ‖G / eφ‖ = ‖G‖ ≤ (‖z‖ - 1)⁻¹!
  have heφ_norm : ‖eφ‖ = 1 := by
    dsimp [eφ]
    rw [show (m : ℂ) * ((φ : ℂ) * I) = ((m * φ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hG_div_le : ‖(∑' n : ℕ, bilateralTerm a u (-(n + 1))) / eφ‖ ≤ (‖z‖ - 1)⁻¹ := by
    rw [norm_div, heφ_norm, div_one]
    exact hG_bound
  -- Split ∑' k  - ℤ, bilateralTerm a u k = partialTheta q z + G
  have hsplit_theta : partialTheta q z / eφ =
      (∑' k : ℤ, bilateralTerm a u k) / eφ -
        (∑' n : ℕ, bilateralTerm a u (-(n + 1))) / eφ := by
    have hts := tsum_of_nat_of_neg_add_one hpos_bilat hneg_bilat.1
    have hpos_eq : (∑' n : ℕ, bilateralTerm a u n) = partialTheta q z := by
      unfold partialTheta
      exact tsum_congr (bilateral_term_nonneg hq hz_ne)
    rw [hts, hpos_eq, add_div, add_sub_cancel_right]
  have ham_lb : Real.log (498 / 10) - 3 / 2 * a ≤ a * (m : ℝ) := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (498 / 10) * q) hR_lb
    rw [Real.log_mul (by norm_num) hq.ne', Real.log_rpow hq] at hlog
    dsimp [a] at *
    linarith
  have hmain_ineq : (‖z‖ - 1)⁻¹ <
      Real.sqrt (2 * Real.pi / a) * Real.exp (((a * (m : ℝ)) ^ 2 - Real.pi ^ 2) / (2 * a)) :=
    large_q_poisson_margin ha ha_ub hR_ge9 ham_lb
  have hre_eφ : 0 < (partialTheta q z / eφ).re := by
    rw [hsplit_theta, Complex.sub_re]
    have hG_re : ((∑' n : ℕ, bilateralTerm a u (-(n + 1))) / eφ).re ≤ (‖z‖ - 1)⁻¹ :=
      (Complex.re_le_norm _).trans hG_div_le
    linarith
  have hzm_polar : z ^ m = ((‖z‖ ^ m : ℝ) : ℂ) * eφ := by
    conv_lhs => rw [hz_polar]
    rw [mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]
  have hdiv_eq : partialTheta q z / z ^ m = (((‖z‖ ^ m)⁻¹ : ℝ) : ℂ) * (partialTheta q z / eφ) := by
    rw [hzm_polar, Complex.ofReal_inv]
    ring
  rw [hdiv_eq, Complex.re_ofReal_mul]
  exact mul_pos (inv_pos.mpr (pow_pos hR_pos m)) hre_eφ

/-- If `Re (partialTheta q z / z ^ m) > 0` on the circle `‖z‖ = R` (`R > 0`), then
`partialTheta q` has exactly `m` zeros (counted with multiplicity) in `‖z‖ < R`. -/
private lemma zero_count_disk_eq_m {q : ℝ} (hq : 0 < q) (hq' : q < 1) (m : ℕ)
    {R : ℝ} (hR : 0 < R)
    (hre : ∀ z ∈ Metric.sphere (0 : ℂ) R, 0 < (partialTheta q z / z ^ m).re) :
    ∃ L : List ℂ,
      L.length = m ∧
      (∀ w ∈ L, ‖w‖ < R) ∧
      (∀ z : ℂ, ‖z‖ < R → (partialTheta q z = 0 ↔ z ∈ L)) := by
  have hf := differentiable_partialTheta hq hq'
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, partialTheta q z ≠ 0 := by
    intro z hz h0
    have := hre z hz
    simp [h0] at this
  obtain ⟨L, hLball, hLiff, hLint⟩ := circleIntegral_logDeriv_eq_card hf hR hsph
  -- Compare with g(z) = z^m, whose log-deriv integral is 2πi * m!
  have hg : Differentiable ℂ (fun z : ℂ => z ^ m) := differentiable_id.pow m
  have hfc : ContinuousOn (deriv (partialTheta q)) (Metric.sphere (0 : ℂ) R) :=
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hf.differentiableOn).deriv.continuousOn.mono
      (Set.subset_univ _)
  have hgc : ContinuousOn (deriv (fun z : ℂ => z ^ m)) (Metric.sphere (0 : ℂ) R) :=
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hg.differentiableOn).deriv.continuousOn.mono
      (Set.subset_univ _)
  have heq := circleIntegral_logDeriv_eq_of_re_pos hR (fun z _ => hf z) (fun z _ => hg z) hfc hgc hre
  have hgm_int : (∮ z in C((0 : ℂ), R), deriv (fun z : ℂ => z ^ m) z / z ^ m) =
      (2 * Real.pi * I) * (m : ℂ) := by
    have hcongr : Set.EqOn (fun z : ℂ => deriv (fun z : ℂ => z ^ m) z / z ^ m)
        (fun z : ℂ => (m : ℂ) • (z - 0)⁻¹) (Metric.sphere (0 : ℂ) R) := by
      intro z hz
      have hz_ne : z ≠ 0 := by
        intro h0; simp [h0] at hz; linarith
      have hd : deriv (fun x : ℂ => x ^ m) z = (m : ℂ) * z ^ (m - 1) :=
        (hasDerivAt_pow m z).deriv
      change deriv (fun x : ℂ => x ^ m) z / z ^ m = (m : ℂ) • (z - 0)⁻¹
      rw [hd, sub_zero, smul_eq_mul]
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp [hz_ne]
    rw [circleIntegral.integral_congr hR.le hcongr, circleIntegral.integral_smul,
      circleIntegral.integral_sub_inv_of_mem_ball (by simp [Metric.mem_ball, hR]),
      smul_eq_mul, mul_comm]
  rw [hLint, hgm_int] at heq
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_pos.ne', Complex.I_ne_zero]
  have hlen_c : (L.length : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI heq
  have hlen : L.length = m := Nat.cast_injective hlen_c
  refine ⟨L, hlen, fun w hw => by simpa [Metric.mem_ball] using hLball w hw,
    fun z hz => hLiff z (by simpa [Metric.mem_ball] using hz)⟩

/-- If `partialTheta q` has `m` zeros in `‖z‖ < R₁` and `m + 1` zeros in `‖z‖ < R₂` (`0 < R₁ < R₂`),
then `partialTheta q` has NO nonreal zero in `R₁ < ‖z‖ < R₂`. -/
private lemma no_nonreal_zero_in_annulus {q : ℝ} (hq : 0 < q) (hq' : q < 1) {m : ℕ}
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (h1 : ∀ z ∈ Metric.sphere (0 : ℂ) R₁, 0 < (partialTheta q z / z ^ m).re)
    (h2 : ∀ z ∈ Metric.sphere (0 : ℂ) R₂, 0 < (partialTheta q z / z ^ (m + 1)).re)
    {z : ℂ} (hz1 : R₁ < ‖z‖) (hz2 : ‖z‖ < R₂) (him : z.im ≠ 0) (hzero : partialTheta q z = 0) :
    False := by
  have hf := differentiable_partialTheta hq hq'
  have hsph1 : ∀ w ∈ Metric.sphere (0 : ℂ) R₁, partialTheta q w ≠ 0 := by
    intro w hw h0; have := h1 w hw; simp [h0] at this
  have hsph2 : ∀ w ∈ Metric.sphere (0 : ℂ) R₂, partialTheta q w ≠ 0 := by
    intro w hw h0; have := h2 w hw; simp [h0] at this
  -- Factor on closedBall 0 R₂ - L₂ has length m+1; its elements in ball 0 R₁ have length m!
  have hne : ∃ z₀ : ℂ, partialTheta q z₀ ≠ 0 := by
    refine ⟨0, ?_⟩
    unfold partialTheta
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
    simp
  obtain ⟨L₂, g₂, hL₂K, hg₂, hg₂K, hfac₂⟩ :=
    factor_zeros_compact hf (isCompact_closedBall (0 : ℂ) R₂) hne
  have hL₂_ball : ∀ w ∈ L₂, ‖w‖ < R₂ := by
    intro w hw
    have hcl : ‖w‖ ≤ R₂ := by simpa [Metric.mem_closedBall] using hL₂K w hw
    have hfw : partialTheta q w = 0 := by
      rw [hfac₂ w, List.prod_eq_zero (List.mem_map.mpr ⟨w, hw, sub_self w⟩), zero_mul]
    exact lt_of_le_of_ne hcl (fun h => hsph2 w (by simpa [Metric.mem_sphere] using h) hfw)
  -- Compute L₂.length = m + 1 via circleIntegral_logDeriv_eq_card
  obtain ⟨L₂', hlen₂', _, _⟩ := zero_count_disk_eq_m hq hq' (m + 1) (hR₁.trans hR₁₂) h2
  -- Actually even simpler - directly get L₂.length = m + 1 by matching the circle integral!
  -- Wait - we can partition L₂ into L_in = L₂.filter (‖·‖ < R₁) and L_out = L₂.filter (¬ ‖·‖ < R₁)!
  -- On C(0, R₁), every factor (z - w) with ‖w‖ > R₁ is nonvanishing on closedBall 0 R₁,
  -- so L_in gives the exact factorization of partialTheta q on closedBall 0 R₁!
  classical
  let L_in := L₂.filter (fun w => decide (‖w‖ < R₁))
  let L_out := L₂.filter (fun w => decide (¬ ‖w‖ < R₁))
  have hperm : L₂.Perm (L_in ++ L_out) := by
    have aux : ∀ (p : ℂ → Bool) (M : List ℂ), M.Perm (M.filter p ++ M.filter (fun w => !p w)) := by
      intro p M
      induction M with
      | nil => simp
      | cons a N ih =>
        cases hpa : p a
        · simp only [List.filter_cons, hpa, Bool.not_false, ↓reduceIte]
          exact (ih.cons a).trans List.perm_middle.symm
        · simp only [List.filter_cons, hpa, Bool.not_true, ↓reduceIte, List.cons_append]
          exact ih.cons a
    have hEq : L_out = L₂.filter (fun w => !(decide (‖w‖ < R₁))) := by
      refine List.filter_congr fun w _ => ?_
      by_cases h : ‖w‖ < R₁ <;> simp [h]
    rw [hEq]
    exact aux (fun w => decide (‖w‖ < R₁)) L₂
  have hlen_split : L₂.length = L_in.length + L_out.length := by
    rw [hperm.length_eq, List.length_append]
  -- Compute L₂.length = m + 1 and L_in.length = m using circleIntegral!
  have hlen_of_fac : ∀ (R : ℝ) (hR : 0 < R) (k : ℕ)
      (hre : ∀ w ∈ Metric.sphere (0 : ℂ) R, 0 < (partialTheta q w / w ^ k).re)
      (M : List ℂ) (g : ℂ → ℂ),
      (∀ w ∈ M, ‖w‖ < R) → Differentiable ℂ g → (∀ w ∈ Metric.closedBall (0 : ℂ) R, g w ≠ 0) →
      (∀ w, partialTheta q w = (M.map (fun u => w - u)).prod * g w) →
      M.length = k := by
    intro R hR k hre M g hM hg hgK hfac
    have hsph : ∀ w ∈ Metric.sphere (0 : ℂ) R, partialTheta q w ≠ 0 := by
      intro w hw h0; have := hre w hw; simp [h0] at this
    -- Integrate deriv f / f around C(0, R) using hfac - equals 2πi * M.length!
    have hcongr : Set.EqOn (fun w => deriv (partialTheta q) w / partialTheta q w)
        (fun w => (M.map (fun u => (w - u)⁻¹)).sum + deriv g w / g w) (Metric.sphere (0 : ℂ) R) :=
      fun w hw => deriv_div_factored hg hfac (hsph w hw)
    have hdg_diff : DifferentiableOn ℂ (fun w => deriv g w / g w) (Metric.closedBall (0 : ℂ) R) := by
      intro w hw
      have hdg : DifferentiableAt ℂ (deriv g) w :=
        ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hg.differentiableOn).deriv
          w (Set.mem_univ w) |>.differentiableAt
      exact (hdg.div (hg w) (hgK w hw)).differentiableWithinAt
    have hint_g : CircleIntegrable (fun w => deriv g w / g w) (0 : ℂ) R :=
      (hdg_diff.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hR.le
    have hint_sum : ∀ N : List ℂ, (∀ u ∈ N, ‖u‖ < R) →
        CircleIntegrable (fun w => (N.map (fun u => (w - u)⁻¹)).sum) (0 : ℂ) R := by
      intro N
      induction N with
      | nil => intro _; simp [circleIntegrable_const]
      | cons a N ih =>
        intro hN
        simp only [List.map_cons, List.sum_cons]
        have ha : CircleIntegrable (fun w => (w - a)⁻¹) (0 : ℂ) R := by
          refine ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => ?_).circleIntegrable hR.le
          have := sub_eq_zero.mp h0; subst this
          have h1 : ‖w‖ = R := by simpa [Metric.mem_sphere] using hw
          linarith [hN w (List.mem_cons_self ..)]
        exact ha.add (ih fun u hu => hN u (List.mem_cons_of_mem a hu))
    have hInt_M : (∮ w in C((0 : ℂ), R), deriv (partialTheta q) w / partialTheta q w) =
        (2 * Real.pi * I) * (M.length : ℂ) := by
      rw [circleIntegral.integral_congr hR.le hcongr,
        circleIntegral.integral_add (hint_sum M hM) hint_g]
      have hg0 : (∮ w in C((0 : ℂ), R), deriv g w / g w) = 0 := by
        apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le Set.countable_empty
          hdg_diff.continuousOn
        intro w ⟨hw, _⟩
        exact hdg_diff.differentiableAt (Metric.closedBall_mem_nhds_of_mem hw)
      rw [hg0, add_zero]
      clear hcongr hfac hdg_diff hint_g hg0 hsph hre hg hgK
      induction M with
      | nil => simp [circleIntegral]
      | cons a N ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ha_b : a ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball] using hM a (List.mem_cons_self ..)
        have ha_int : CircleIntegrable (fun w => (w - a)⁻¹) (0 : ℂ) R := by
          simpa using hint_sum [a] (by simpa using hM a (List.mem_cons_self ..))
        have hN : ∀ u ∈ N, ‖u‖ < R := fun u hu => hM u (List.mem_cons_of_mem a hu)
        rw [circleIntegral.integral_add ha_int (hint_sum N hN),
          circleIntegral.integral_sub_inv_of_mem_ball ha_b, ih hN]
        ring
    -- Compare with zero_count_disk_eq_m!
    obtain ⟨L₀, hL₀_ball, _, hL₀_int⟩ := circleIntegral_logDeriv_eq_card hf hR hsph
    -- And we already know circleIntegral_logDeriv = 2πi * k from zero_count_disk_eq_m's proof -
    have hg_pow : Differentiable ℂ (fun w : ℂ => w ^ k) := differentiable_id.pow k
    have hfc : ContinuousOn (deriv (partialTheta q)) (Metric.sphere (0 : ℂ) R) :=
      ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hf.differentiableOn).deriv.continuousOn.mono
        (Set.subset_univ _)
    have hgc : ContinuousOn (deriv (fun w : ℂ => w ^ k)) (Metric.sphere (0 : ℂ) R) :=
      ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hg_pow.differentiableOn).deriv.continuousOn.mono
        (Set.subset_univ _)
    have heq := circleIntegral_logDeriv_eq_of_re_pos hR (fun w _ => hf w) (fun w _ => hg_pow w) hfc hgc hre
    have hgk_int : (∮ w in C((0 : ℂ), R), deriv (fun w : ℂ => w ^ k) w / w ^ k) =
        (2 * Real.pi * I) * (k : ℂ) := by
      have hcongr2 : Set.EqOn (fun w : ℂ => deriv (fun w : ℂ => w ^ k) w / w ^ k)
          (fun w : ℂ => (k : ℂ) • (w - 0)⁻¹) (Metric.sphere (0 : ℂ) R) := by
        intro w hw
        have hw_ne : w ≠ 0 := by intro h0; simp [h0] at hw; linarith
        change deriv (fun x : ℂ => x ^ k) w / w ^ k = (k : ℂ) • (w - 0)⁻¹
        rw [(hasDerivAt_pow k w).deriv, sub_zero, smul_eq_mul]
        cases k with
        | zero => simp
        | succ r => simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hw_ne]
      rw [circleIntegral.integral_congr hR.le hcongr2, circleIntegral.integral_smul,
        circleIntegral.integral_sub_inv_of_mem_ball (by simp [Metric.mem_ball, hR]),
        smul_eq_mul, mul_comm]
    rw [hInt_M, hgk_int] at heq
    have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', Complex.I_ne_zero]
    exact Nat.cast_injective (mul_left_cancel₀ h2piI heq)
  have hlen₂ : L₂.length = m + 1 :=
    hlen_of_fac R₂ (hR₁.trans hR₁₂) (m + 1) h2 L₂ g₂ hL₂_ball hg₂ hg₂K hfac₂
  let g₁ : ℂ → ℂ := fun w => (L_out.map (fun u => w - u)).prod * g₂ w
  have hg₁ : Differentiable ℂ g₁ := by
    have hprod_diff : ∀ N : List ℂ, Differentiable ℂ (fun w => (N.map (fun u => w - u)).prod) := by
      intro N; induction N with
      | nil => simp [differentiable_const]
      | cons a N ih =>
        have hfn : (fun w => ((a :: N).map (fun u => w - u)).prod) =
            fun w => (w - a) * (N.map (fun u => w - u)).prod := funext fun w => by simp
        rw [hfn]
        exact (differentiable_id.sub (differentiable_const a)).mul ih
    exact (hprod_diff L_out).mul hg₂
  have hg₁K : ∀ w ∈ Metric.closedBall (0 : ℂ) R₁, g₁ w ≠ 0 := by
    intro w hw
    have hwR₁ : ‖w‖ ≤ R₁ := by simpa [Metric.mem_closedBall] using hw
    have hwR₂ : w ∈ Metric.closedBall (0 : ℂ) R₂ :=
      Metric.closedBall_subset_closedBall hR₁₂.le hw
    refine mul_ne_zero ?_ (hg₂K w hwR₂)
    intro h0
    obtain ⟨u, hu_mem, hu_sub⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have hwu : w = u := sub_eq_zero.mp hu_sub
    subst hwu
    have hu_filt := List.mem_filter.mp hu_mem
    have hnotlt : ¬ ‖w‖ < R₁ := by simpa using hu_filt.2
    have hnorm_eq : ‖w‖ = R₁ := le_antisymm hwR₁ (not_lt.mp hnotlt)
    have hfw : partialTheta q w = 0 := by
      rw [hfac₂ w, List.prod_eq_zero (List.mem_map.mpr ⟨w, hu_filt.1, sub_self w⟩), zero_mul]
    exact hsph1 w (by simpa [Metric.mem_sphere] using hnorm_eq) hfw
  have hfac₁ : ∀ w, partialTheta q w = (L_in.map (fun u => w - u)).prod * g₁ w := by
    intro w
    rw [hfac₂ w]
    have hp : (L₂.map (fun u => w - u)).prod =
        (L_in.map (fun u => w - u)).prod * (L_out.map (fun u => w - u)).prod := by
      rw [← List.prod_append, ← List.map_append]
      exact (hperm.map (fun u => w - u)).prod_eq
    rw [hp]; dsimp [g₁]; ring
  have hL_in_ball : ∀ w ∈ L_in, ‖w‖ < R₁ := by
    intro w hw; simpa using (List.mem_filter.mp hw).2
  have hlen₁ : L_in.length = m :=
    hlen_of_fac R₁ hR₁ m h1 L_in g₁ hL_in_ball hg₁ hg₁K hfac₁
  have hlen_out : L_out.length = 1 := by omega
  -- Now BOTH z and conj z belong to L_out, and z ≠ conj z!
  have hmem_out : ∀ w : ℂ, R₁ < ‖w‖ → ‖w‖ < R₂ → partialTheta q w = 0 → w ∈ L_out := by
    intro w hw1 hw2 hfw
    have hgz : g₂ w ≠ 0 := hg₂K w (by simpa [Metric.mem_closedBall] using hw2.le)
    rw [hfac₂ w] at hfw
    have hprod0 : (L₂.map (fun u => w - u)).prod = 0 := (mul_eq_zero.mp hfw).resolve_right hgz
    obtain ⟨u, hu, hsub⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hprod0)
    have : w = u := sub_eq_zero.mp hsub; subst this
    exact List.mem_filter.mpr ⟨hu, by simp [not_lt.mpr hw1.le]⟩
  have hz_out : z ∈ L_out := hmem_out z hz1 hz2 hzero
  have hzc_zero : partialTheta q (starRingEnd ℂ z) = 0 := by
    rw [partialTheta_conj, hzero, map_zero]
  have hzc_out : starRingEnd ℂ z ∈ L_out :=
    hmem_out (starRingEnd ℂ z) (by simpa using hz1) (by simpa using hz2) hzc_zero
  have hne_conj : z ≠ starRingEnd ℂ z := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact him (by linarith)
  -- A list of length 1 cannot contain two distinct elements!
  cases hL : L_out with
  | nil => simp [hL] at hlen_out
  | cons a rest =>
    cases rest with
    | cons b tail => simp [hL] at hlen_out
    | nil =>
      rw [hL] at hz_out hzc_out
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_out hzc_out
      exact hne_conj (hz_out.trans hzc_out.symm)

/-- Theorem 3 (Kostov arXiv:2501.15866): all nonreal zeros of `partialTheta q` satisfy
`‖z‖ < 49.8` (in fact for every `q ∈ (0, 1)` and every nonreal zero `z`). -/
private theorem theorem3 :
    ∀ (q : ℝ), 0 < q → q < 1 → ∀ z : ℂ,
      z.im ≠ 0 → z.re < 0 → partialTheta q z = 0 →
      ‖z‖ < (498 / 10 : ℝ) := by
  intro q hq hq' z him _ hzero
  by_contra hge
  push Not at hge
  have hR_pos : 0 < ‖z‖ := by linarith
  let a : ℝ := -Real.log q
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq hq')
  -- Define R m = q ^ (-(m  - ℝ) - 1/2) = exp((m + 1/2) * a)
  let R : ℕ → ℝ := fun m => q ^ (-(m : ℝ) - 1 / 2)
  have hR_eq : ∀ m : ℕ, R m = Real.exp (((m : ℝ) + 1 / 2) * a) := by
    intro m
    dsimp [R, a]
    rw [Real.rpow_def_of_pos hq]
    congr 1; ring
  have hR_pos' : ∀ m : ℕ, 0 < R m := fun m => by rw [hR_eq]; exact Real.exp_pos _
  have hR_mono : ∀ m : ℕ, R m < R (m + 1) := by
    intro m
    rw [hR_eq, hR_eq]
    apply Real.exp_lt_exp.mpr
    push_cast; nlinarith
  rcases le_or_gt q (1 / 5) with hq5 | hq5
  · -- Small q ≤ 1/5: ZERO nonreal zeros anywhere!
    by_cases h0 : ‖z‖ < R 0
    · obtain ⟨L, hlen, _, hiff⟩ := zero_count_disk_eq_m hq hq' 0 (hR_pos' 0)
        (fun w hw => re_div_pow_pos_small_q hq hq5 0 (by simpa [Metric.mem_sphere, R] using hw))
      have hzL : z ∈ L := (hiff z h0).mp hzero
      cases L with
      | nil => simp at hzL
      | cons _ _ => simp at hlen
    · push Not at h0
      -- Pick m = Nat.floor (Real.log ‖z‖ / a - 1/2) so R m ≤ ‖z‖ < R (m + 1)
      have hlog_ge : 1 / 2 ≤ Real.log ‖z‖ / a := by
        rw [le_div_iff₀ ha]
        have h := Real.log_le_log (hR_pos' 0) h0
        rw [hR_eq 0, Real.log_exp] at h
        simpa using h
      let m : ℕ := Nat.floor (Real.log ‖z‖ / a - 1 / 2)
      have hm_le : R m ≤ ‖z‖ := by
        rw [hR_eq m, ← Real.log_le_log_iff (Real.exp_pos _) hR_pos, Real.log_exp]
        have hfl := Nat.floor_le (show 0 ≤ Real.log ‖z‖ / a - 1 / 2 by linarith)
        have h1 : (m : ℝ) + 1 / 2 ≤ Real.log ‖z‖ / a := by dsimp [m]; linarith
        exact (le_div_iff₀ ha).mp h1
      have hm_lt : ‖z‖ < R (m + 1) := by
        rw [hR_eq (m + 1), ← Real.log_lt_log_iff hR_pos (Real.exp_pos _), Real.log_exp]
        have hfl := Nat.lt_floor_add_one (Real.log ‖z‖ / a - 1 / 2)
        have h1 : Real.log ‖z‖ / a < ((m + 1 : ℕ) : ℝ) + 1 / 2 := by
          dsimp [m]; push_cast; linarith
        exact (div_lt_iff₀ ha).mp h1
      by_cases heq : ‖z‖ = R m
      · have hpos := re_div_pow_pos_small_q hq hq5 m heq
        simp [hzero] at hpos
      · exact no_nonreal_zero_in_annulus hq hq' (hR_pos' m) (hR_mono m)
          (fun w hw => re_div_pow_pos_small_q hq hq5 m (by simpa [Metric.mem_sphere, R] using hw))
          (fun w hw => re_div_pow_pos_small_q hq hq5 (m + 1) (by simpa [Metric.mem_sphere, R] using hw))
          (lt_of_le_of_ne hm_le (Ne.symm heq)) hm_lt him hzero
  · -- Large q > 1/5: ‖z‖ ≥ 49.8 > R 0 = q^{-1/2} (since q > 1/5 ⇒ q^{-1/2} < √5 < 3 < 49.8)!
    have hR0_lt : R 0 < ‖z‖ := by
      have h1 : R 0 ^ 2 < 5 := by
        dsimp [R]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
        norm_num
        rw [Real.rpow_neg_one]
        exact (inv_lt_comm₀ hq (by norm_num)).2 (by linarith)
      nlinarith [hR_pos' 0]
    have hlog_ge : 1 / 2 ≤ Real.log ‖z‖ / a := by
      rw [le_div_iff₀ ha]
      have h := Real.log_le_log (hR_pos' 0) hR0_lt.le
      rw [hR_eq 0, Real.log_exp] at h
      simpa using h
    let m : ℕ := Nat.floor (Real.log ‖z‖ / a - 1 / 2)
    have hm_le : R m ≤ ‖z‖ := by
      rw [hR_eq m, ← Real.log_le_log_iff (Real.exp_pos _) hR_pos, Real.log_exp]
      have hfl := Nat.floor_le (show 0 ≤ Real.log ‖z‖ / a - 1 / 2 by linarith)
      have h1 : (m : ℝ) + 1 / 2 ≤ Real.log ‖z‖ / a := by dsimp [m]; linarith
      exact (le_div_iff₀ ha).mp h1
    have hm_lt : ‖z‖ < R (m + 1) := by
      rw [hR_eq (m + 1), ← Real.log_lt_log_iff hR_pos (Real.exp_pos _), Real.log_exp]
      have hfl := Nat.lt_floor_add_one (Real.log ‖z‖ / a - 1 / 2)
      have h1 : Real.log ‖z‖ / a < ((m + 1 : ℕ) : ℝ) + 1 / 2 := by
        dsimp [m]; push_cast; linarith
      exact (div_lt_iff₀ ha).mp h1
    have hRm_lb : (498 / 10 : ℝ) * q ≤ R m := by
      have hmul : R (m + 1) * q = R m := by
        rw [hR_eq, hR_eq, show q = Real.exp (-a) by dsimp [a]; rw [neg_neg, Real.exp_log hq],
          ← Real.exp_add]
        congr 1; push_cast; ring
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right (hge.trans hm_lt.le) hq.le
    have hRm1_lb : (498 / 10 : ℝ) * q ≤ R (m + 1) := hRm_lb.trans (hR_mono m).le
    by_cases heq : ‖z‖ = R m
    · have hpos := re_div_pow_pos_large_q hq5.le hq' m heq hRm_lb
      simp [hzero] at hpos
    · exact no_nonreal_zero_in_annulus hq hq' (hR_pos' m) (hR_mono m)
        (fun w hw => re_div_pow_pos_large_q hq5.le hq' m (by simpa [Metric.mem_sphere, R] using hw) hRm_lb)
        (fun w hw => re_div_pow_pos_large_q hq5.le hq' (m + 1) (by simpa [Metric.mem_sphere, R] using hw) hRm1_lb)
        (lt_of_le_of_ne hm_le (Ne.symm heq)) hm_lt him hzero


-- ============================================================================
-- Section 4 - Theorem 2(2) (no zeros with Re(z) ≥ 0 for q ∈ (0, (1/5)^(1/4)])
-- ============================================================================

private lemma partialTheta_even_odd {q : ℝ} (hq : 0 < q) (hq' : q < 1) (z : ℂ) :
    partialTheta q z =
      partialTheta (q ^ 4) (z ^ 2 / (q : ℂ)) +
        (q : ℂ) * z * partialTheta (q ^ 4) ((q : ℂ) * z ^ 2) := by
  have hq4_pos : 0 < q ^ 4 := pow_pos hq 4
  have hq4_lt : q ^ 4 < 1 := pow_lt_one₀ hq.le hq' (by norm_num)
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hs_even : Summable (fun k : ℕ => term q z (2 * k)) :=
    (summable_term hq hq' z).comp_injective (mul_right_injective₀ (by norm_num))
  have hs_odd : Summable (fun k : ℕ => term q z (2 * k + 1)) :=
    (summable_term hq hq' z).comp_injective (fun a b h => by omega)
  have heven : ∀ k : ℕ, term q z (2 * k) = term (q ^ 4) (z ^ 2 / (q : ℂ)) k := by
    intro k
    simp only [term, Complex.ofReal_pow, div_pow, ← pow_mul]
    have hexp : 2 * k * (2 * k + 1) / 2 = 4 * (k * (k + 1) / 2) - k := by
      have h2 := triangle_twice k
      have h1 : 2 * k * (2 * k + 1) / 2 = k * (2 * k + 1) := by
        rw [mul_assoc, Nat.mul_div_right _ (by norm_num)]
      rw [h1]
      have hge : k ≤ 4 * (k * (k + 1) / 2) := by nlinarith
      zify [hge] at h2 ⊢; nlinarith
    have hge : k ≤ 4 * (k * (k + 1) / 2) := by
      have h2 := triangle_twice k; nlinarith
    have hmul_pow : (q : ℂ) ^ (2 * k * (2 * k + 1) / 2) * (q : ℂ) ^ k =
        (q : ℂ) ^ (4 * (k * (k + 1) / 2)) := by
      rw [← pow_add, hexp, Nat.sub_add_cancel hge]
    rw [mul_div_assoc', eq_div_iff (pow_ne_zero k hq_ne)]
    calc
      (q : ℂ) ^ (2 * k * (2 * k + 1) / 2) * z ^ (2 * k) * (q : ℂ) ^ k
        = ((q : ℂ) ^ (2 * k * (2 * k + 1) / 2) * (q : ℂ) ^ k) * z ^ (2 * k) := by ring
      _ = (q : ℂ) ^ (4 * (k * (k + 1) / 2)) * z ^ (2 * k) := by rw [hmul_pow]
  have hodd : ∀ k : ℕ, term q z (2 * k + 1) = (q : ℂ) * z * term (q ^ 4) ((q : ℂ) * z ^ 2) k := by
    intro k
    simp only [term, Complex.ofReal_pow, mul_pow, ← pow_mul]
    have hexp : (2 * k + 1) * (2 * k + 1 + 1) / 2 = 1 + 4 * (k * (k + 1) / 2) + k := by
      have h2 := triangle_twice k
      have h1 : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
      rw [h1, Nat.mul_div_right _ (by norm_num)]
      have h3 : (2 * k + 1) * (k + 1) = 1 + 2 * (k * (k + 1)) + k := by ring
      omega
    rw [hexp, pow_add, pow_add, pow_one, pow_succ]
    ring
  unfold partialTheta
  change ∑' j, term q z j = (∑' k, term (q ^ 4) (z ^ 2 / ↑q) k) + ↑q * z * (∑' k, term (q ^ 4) (↑q * z ^ 2) k)
  rw [← tsum_even_add_odd hs_even hs_odd, ← tsum_mul_left]
  congr 1
  · exact tsum_congr heven
  · exact tsum_congr hodd

/-- For `v ∈ (0, 1)` and `m ≥ 1`, `partialTheta v (-(v⁻¹ ^ m))` is real and strictly positive. -/
private lemma partialTheta_neg_pow_pos {v : ℝ} (hv : 0 < v) (hv' : v < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < (partialTheta v ((-(v⁻¹ ^ m) : ℝ) : ℂ)).re := by
  rw [partialTheta_real_eq, Complex.ofReal_re]
  let f : ℕ → ℝ := fun j => v ^ (j * (j + 1) / 2) * (-(v⁻¹ ^ m)) ^ j
  have hsum : Summable f := by
    have h := (summable_term hv hv' ((-(v⁻¹ ^ m) : ℝ) : ℂ))
    have hre : Summable (fun j => (term v ((-(v⁻¹ ^ m) : ℝ) : ℂ) j).re) :=
      Complex.reCLM.summable h
    refine hre.congr fun j => ?_
    simp only [term, f, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hsum.sum_add_tsum_nat_add (2 * m)]
  -- 1. Finite sum ∑ j < 2m, f j = 0 by reflection j ↦ 2m - 1 - j
  have hfin : ∑ j ∈ Finset.range (2 * m), f j = 0 := by
    have hrefl : ∑ j ∈ Finset.range (2 * m), f j = ∑ j ∈ Finset.range (2 * m), -f j := by
      conv_lhs => rw [← Finset.sum_range_reflect f (2 * m)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < 2 * m := Finset.mem_range.mp hj
      dsimp [f]
      rw [neg_pow, neg_pow]
      have hsign : (-1 : ℝ) ^ (2 * m - 1 - j) = -((-1 : ℝ) ^ j) := by
        have hsum_idx : (2 * m - 1 - j) + j = 2 * m - 1 := by omega
        have hmul : (-1 : ℝ) ^ (2 * m - 1 - j) * (-1 : ℝ) ^ j = -1 := by
          rw [← pow_add, hsum_idx]
          have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
          exact hodd.neg_one_pow
        have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℝ) ^ (2 * m - 1 - j)
            = ((-1 : ℝ) ^ (2 * m - 1 - j) * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by rw [mul_assoc, hsq, mul_one]
          _ = -((-1 : ℝ) ^ j) := by rw [hmul]; ring
      have hpow_eq : v ^ ((2 * m - 1 - j) * (2 * m - 1 - j + 1) / 2) * (v⁻¹ ^ m) ^ (2 * m - 1 - j) =
          v ^ (j * (j + 1) / 2) * (v⁻¹ ^ m) ^ j := by
        have h1 : (2 * m - 1 - j) * (2 * m - 1 - j + 1) / 2 + j * m =
            (2 * m - 1 - j) * m + j * (j + 1) / 2 := by
          have ht1 := triangle_twice (2 * m - 1 - j)
          have ht2 := triangle_twice j
          have hjle : j ≤ 2 * m - 1 := by omega
          have h2m : 2 * m - 1 - j + 1 = 2 * m - j := by omega
          have hm2 : 2 * ((2 * m - 1 - j) * (2 * m - 1 - j + 1) / 2 + j * m) =
              2 * ((2 * m - 1 - j) * m + j * (j + 1) / 2) := by
            rw [Nat.mul_add 2, Nat.mul_add 2, ht1, ht2, h2m]
            zify [hj'.le, hjle, (show 1 ≤ 2 * m by omega)]
            ring
          exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hm2
        rw [← pow_mul, ← pow_mul, inv_pow, inv_pow]
        have hpos1 : v ^ (m * (2 * m - 1 - j)) ≠ 0 := pow_ne_zero _ hv.ne'
        have hpos2 : v ^ (m * j) ≠ 0 := pow_ne_zero _ hv.ne'
        field_simp [hpos1, hpos2]
        rw [← pow_add, ← pow_add, mul_comm m j, mul_comm m (2 * m - 1 - j), h1]
      rw [hsign]
      linear_combination -((-1 : ℝ) ^ j) * hpow_eq
    rw [Finset.sum_neg_distrib] at hrefl
    linarith
  rw [hfin, zero_add]
  -- 2. Tail ∑' k, f (k + 2m) > 0 by pairing (2r, 2r+1)!
  have htail_eq : ∀ k : ℕ, f (k + 2 * m) = (-1 : ℝ) ^ k * v ^ (m + k * (k + 1) / 2 + k * m) := by
    intro k
    dsimp [f]
    rw [neg_pow, pow_add, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, mul_one,
      ← pow_mul, inv_pow]
    have hexp : (k + 2 * m) * (k + 2 * m + 1) / 2 = (m + k * (k + 1) / 2 + k * m) + m * (k + 2 * m) := by
      have ht1 := triangle_twice (k + 2 * m)
      have ht2 := triangle_twice k
      nlinarith
    rw [hexp, pow_add]
    have hv_ne : v ^ (m * (k + 2 * m)) ≠ 0 := pow_ne_zero _ hv.ne'
    field_simp [hv_ne]
  have hs_tail : Summable (fun k : ℕ => f (k + 2 * m)) := (summable_nat_add_iff (2 * m)).2 hsum
  have hs_e : Summable (fun r : ℕ => f (2 * r + 2 * m)) :=
    hs_tail.comp_injective (mul_right_injective₀ (by norm_num))
  have hs_o : Summable (fun r : ℕ => f (2 * r + 1 + 2 * m)) :=
    hs_tail.comp_injective (fun a b h => by omega)
  rw [← tsum_even_add_odd (f := fun k => f (k + 2 * m)) hs_e hs_o, ← hs_e.tsum_add hs_o]
  have hpair_pos : ∀ r : ℕ, 0 < f (2 * r + 2 * m) + f (2 * r + 1 + 2 * m) := by
    intro r
    rw [htail_eq (2 * r), htail_eq (2 * r + 1)]
    have he1 : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
    have ho1 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_succ, he1]; ring
    rw [he1, ho1, one_mul, neg_one_mul]
    have hlt : m + (2 * r) * (2 * r + 1) / 2 + (2 * r) * m <
        m + (2 * r + 1) * (2 * r + 1 + 1) / 2 + (2 * r + 1) * m := by
      rw [triangle_succ]; nlinarith
    have hpow_lt : v ^ (m + (2 * r + 1) * (2 * r + 1 + 1) / 2 + (2 * r + 1) * m) <
        v ^ (m + (2 * r) * (2 * r + 1) / 2 + (2 * r) * m) :=
      pow_lt_pow_right_of_lt_one₀ hv hv' hlt
    linarith
  have h0_lt := (hs_e.add hs_o).le_tsum (0 : ℕ) (fun r _ => (hpair_pos r).le)
  exact lt_of_lt_of_le (hpair_pos 0) h0_lt

/-- For `q ∈ (0, (1/5)^(1/4)]`, `k : ℕ`, and `b ∈ {5, 7}`,
`partialTheta (q ^ 4) (-(q⁻¹ ^ (8*k + b)))` is real and strictly negative. -/
private lemma partialTheta_neg_quarter_neg {q : ℝ} (hq : 0 < q) (hq4 : q ^ 4 ≤ 1 / 5)
    (k : ℕ) {b : ℕ} (hb : b = 5 ∨ b = 7) :
    (partialTheta (q ^ 4) ((-(q⁻¹ ^ (8 * k + b)) : ℝ) : ℂ)).re < 0 := by
  have hq_lt67 : q < 67 / 100 := by
    by_contra h
    push Not at h
    have h4 : (67 / 100 : ℝ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    norm_num at h4; linarith
  have hq' : q < 1 := by linarith
  have hq_comb : q + q ^ 3 < 1 := by
    have h3 : q ^ 3 < (67 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ hq_lt67 hq.le (by norm_num)
    norm_num at h3; linarith
  have hv : 0 < q ^ 4 := pow_pos hq 4
  have hv' : q ^ 4 < 1 := pow_lt_one₀ hq.le hq' (by norm_num)
  rw [partialTheta_real_eq, Complex.ofReal_re]
  let f : ℕ → ℝ := fun j => (q ^ 4) ^ (j * (j + 1) / 2) * (-(q⁻¹ ^ (8 * k + b))) ^ j
  have hsum : Summable f := by
    have h := summable_term hv hv' ((-(q⁻¹ ^ (8 * k + b)) : ℝ) : ℂ)
    refine (Complex.reCLM.summable h).congr fun j => ?_
    simp only [Complex.reCLM_apply, term, f, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hf_ratio : ∀ j : ℕ, |f (j + 1)| = |f j| * (q ^ (4 * (j + 1)) * q⁻¹ ^ (8 * k + b)) := by
    intro j
    dsimp [f]
    simp only [abs_mul, abs_pow, abs_neg, abs_of_pos hv, abs_of_pos (pow_pos (inv_pos.mpr hq) _)]
    rw [triangle_succ, pow_add, pow_succ (q⁻¹ ^ (8 * k + b)), ← pow_mul q 4 (j + 1)]
    ring
  have hf_sign_even : ∀ i : ℕ, 0 < f (2 * i) := by
    intro i; dsimp [f]
    rw [neg_pow, show (-1 : ℝ) ^ (2 * i) = 1 by rw [pow_mul]; norm_num, one_mul]
    positivity
  have hf_sign_odd : ∀ i : ℕ, f (2 * i + 1) < 0 := by
    intro i; dsimp [f]
    rw [neg_pow, pow_succ (-1 : ℝ), show (-1 : ℝ) ^ (2 * i) = 1 by rw [pow_mul]; norm_num]
    have hpos : 0 < (q ^ 4) ^ ((2 * i + 1) * (2 * i + 1 + 1) / 2) * (q⁻¹ ^ (8 * k + b)) ^ (2 * i + 1) := by
      positivity
    linarith
  -- (A) ∑ j < 2*k, f j ≤ 0
  have hpartA : ∑ j ∈ Finset.range (2 * k), f j ≤ 0 := by
    have hpair : ∀ i : ℕ, i < k → f (2 * i) + f (2 * i + 1) ≤ 0 := by
      intro i hi
      have he := hf_sign_even i
      have ho := hf_sign_odd i
      have hr := hf_ratio (2 * i)
      rw [abs_of_neg ho, abs_of_pos he] at hr
      have hexp : 4 * (2 * i + 1) < 8 * k + b := by omega
      have hgt1 : 1 < q ^ (4 * (2 * i + 1)) * q⁻¹ ^ (8 * k + b) := by
        rw [inv_pow, ← div_eq_mul_inv, one_lt_div (pow_pos hq _)]
        exact pow_lt_pow_right_of_lt_one₀ hq hq' hexp
      nlinarith
    have hsum_pair : ∀ m : ℕ, m ≤ k → ∑ j ∈ Finset.range (2 * m), f j ≤ 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [ih (by omega), hpair m (by omega)]
    exact hsum_pair k le_rfl
  -- (B) f (2*k) + f (2*k+1) + f (2*k+2) < 0
  have hpartB : f (2 * k) + f (2 * k + 1) + f (2 * k + 2) < 0 := by
    have he0 := hf_sign_even k
    have ho1 := hf_sign_odd k
    have he2 := hf_sign_even (k + 1)
    have h1 := hf_ratio (2 * k)
    have h2 := hf_ratio (2 * k + 1)
    rw [abs_of_neg ho1, abs_of_pos he0] at h1
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h2
    rw [abs_of_pos he2, abs_of_neg ho1] at h2
    have hr1 : q ^ (4 * (2 * k + 1)) * q⁻¹ ^ (8 * k + b) = q⁻¹ ^ (b - 4) := by
      rw [inv_pow, inv_pow, show 8 * k + b = 4 * (2 * k + 1) + (b - 4) by omega, pow_add]
      field_simp [pow_ne_zero _ hq.ne']
    have hr2 : q ^ (4 * (2 * (k + 1))) * q⁻¹ ^ (8 * k + b) = q ^ (8 - b) := by
      rw [inv_pow, show 4 * (2 * (k + 1)) = (8 * k + b) + (8 - b) by omega, pow_add]
      field_simp [pow_ne_zero _ hq.ne']
    rw [hr1] at h1
    rw [hr2] at h2
    have h_f0 : f (2 * k) = (-f (2 * k + 1)) * q ^ (b - 4) := by
      rw [h1, inv_pow]; field_simp [pow_ne_zero _ hq.ne']
    have h_f2 : f (2 * k + 2) = (-f (2 * k + 1)) * q ^ (8 - b) := by
      simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using h2
    have hsum_q : q ^ (b - 4) + q ^ (8 - b) = q + q ^ 3 := by
      rcases hb with rfl | rfl
      · norm_num
      · norm_num; ring
    have hneg_pos : 0 < -f (2 * k + 1) := by linarith
    have htot : f (2 * k) + f (2 * k + 1) + f (2 * k + 2) = (-f (2 * k + 1)) * (q + q ^ 3 - 1) := by
      rw [h_f0, h_f2]; linear_combination (-f (2 * k + 1)) * hsum_q
    rw [htot]
    nlinarith only [hneg_pos, hq_comb]
  -- (C) ∑' r, f (r + (2*k + 3)) ≤ 0
  have hpartC : ∑' r : ℕ, f (r + (2 * k + 3)) ≤ 0 := by
    have hs_t : Summable (fun r : ℕ => f (r + (2 * k + 3))) := (summable_nat_add_iff (2 * k + 3)).2 hsum
    have hs_e : Summable (fun i : ℕ => f (2 * i + (2 * k + 3))) :=
      hs_t.comp_injective (mul_right_injective₀ (by norm_num))
    have hs_o : Summable (fun i : ℕ => f (2 * i + 1 + (2 * k + 3))) :=
      hs_t.comp_injective (fun a b h => by omega)
    rw [← tsum_even_add_odd (f := fun r => f (r + (2 * k + 3))) hs_e hs_o, ← hs_e.tsum_add hs_o]
    refine tsum_nonpos fun i => ?_
    have ho : f (2 * i + (2 * k + 3)) < 0 := by
      rw [show 2 * i + (2 * k + 3) = 2 * (i + k + 1) + 1 by omega]
      exact hf_sign_odd (i + k + 1)
    have he : 0 < f (2 * i + 1 + (2 * k + 3)) := by
      rw [show 2 * i + 1 + (2 * k + 3) = 2 * (i + k + 2) by omega]
      exact hf_sign_even (i + k + 2)
    have hr := hf_ratio (2 * i + (2 * k + 3))
    rw [show 2 * i + (2 * k + 3) + 1 = 2 * i + 1 + (2 * k + 3) by omega,
      abs_of_pos he, abs_of_neg ho] at hr
    have hexp : 8 * k + b < 4 * (2 * i + 1 + (2 * k + 3)) := by omega
    have hlt1 : q ^ (4 * (2 * i + 1 + (2 * k + 3))) * q⁻¹ ^ (8 * k + b) < 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hq _)]
      exact pow_lt_pow_right_of_lt_one₀ hq hq' hexp
    nlinarith only [ho, he, hr, hlt1]
  rw [← hsum.sum_add_tsum_nat_add (2 * k + 3),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  linarith

/-- For `q ∈ (0, (1/5)^(1/4)]`, `partialTheta q` has no purely imaginary zeros. -/
private lemma no_imag_zeros {q : ℝ} (hq : 0 < q) (hq4 : q ^ 4 ≤ 1 / 5) (y : ℝ) :
    partialTheta q ((y : ℂ) * I) ≠ 0 := by
  have hq' : q < 1 := by
    by_contra h; push Not at h
    have : (1 : ℝ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    norm_num at this; linarith
  have hv : 0 < q ^ 4 := pow_pos hq 4
  have hv' : q ^ 4 < 1 := pow_lt_one₀ hq.le hq' (by norm_num)
  intro hzero
  by_cases hy0 : y = 0
  · subst hy0
    have h0 : partialTheta q 0 = 1 := by
      unfold partialTheta
      rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp
    simp [h0] at hzero
  -- Split partialTheta q (y * I) = partialTheta (q^4) (-q⁻¹ * y^2) + I * q * y * partialTheta (q^4) (-q * y^2)
  have hsplit := partialTheta_even_odd hq hq' ((y : ℂ) * I)
  have hsq : ((y : ℂ) * I) ^ 2 = ((-(y ^ 2) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [hzero, hsq] at hsplit
  have he1 : ((-(y ^ 2) : ℝ) : ℂ) / (q : ℂ) = ((-(q⁻¹ * y ^ 2) : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hq.ne']
  have he2 : (q : ℂ) * ((-(y ^ 2) : ℝ) : ℂ) = ((-(q * y ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [he1, he2, partialTheta_real_eq, partialTheta_real_eq] at hsplit
  -- Take real and imaginary parts of hsplit!
  have hre0 : (∑' j : ℕ, (q ^ 4) ^ (j * (j + 1) / 2) * (-(q⁻¹ * y ^ 2)) ^ j) = 0 := by
    have := congrArg Complex.re hsplit
    simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero] at this
    exact this.symm
  have him0 : (∑' j : ℕ, (q ^ 4) ^ (j * (j + 1) / 2) * (-(q * y ^ 2)) ^ j) = 0 := by
    have := congrArg Complex.im hsplit
    simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add] at this
    have hqy : q * y ≠ 0 := mul_ne_zero hq.ne' hy0
    have : q * y * (∑' j : ℕ, (q ^ 4) ^ (j * (j + 1) / 2) * (-(q * y ^ 2)) ^ j) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hqy
  have hz1 : partialTheta (q ^ 4) ((-(q * y ^ 2) : ℝ) : ℂ) = 0 := by
    rw [partialTheta_real_eq, him0, Complex.ofReal_zero]
  have hz2 : partialTheta (q ^ 4) ((-(q⁻¹ * y ^ 2) : ℝ) : ℂ) = 0 := by
    rw [partialTheta_real_eq, hre0, Complex.ofReal_zero]
  -- Pick k large enough so q⁻¹ * y^2 < q⁻¹ ^ (8*k + 10)
  have hqinv_gt1 : 1 < q⁻¹ := one_lt_inv₀ hq |>.2 hq'
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q⁻¹ * y ^ 2 < q⁻¹ ^ (8 * k + 10) := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hqinv_gt1).eventually_gt_atTop (q⁻¹ * y ^ 2)).exists
    exact ⟨n, hn.trans (pow_lt_pow_right₀ hqinv_gt1 (by omega))⟩
  -- Count zeros of partialTheta (q^4) in ‖w‖ < (q^4)^(-(2k+2) - 1/2) = q⁻¹^(8k+10)!
  let R : ℝ := q⁻¹ ^ (8 * k + 10)
  have hR_eq : R = (q ^ 4) ^ (-((2 * k + 2 : ℕ) : ℝ) - 1 / 2) := by
    dsimp [R]
    rw [← Real.rpow_natCast q 4, ← Real.rpow_mul hq.le, inv_pow, ← Real.rpow_natCast q,
      ← Real.rpow_neg hq.le]
    congr 1; push_cast; ring
  have hR_pos : 0 < R := pow_pos (inv_pos.mpr hq) _
  obtain ⟨L, hL_len, _, hL_iff⟩ := zero_count_disk_eq_m hv hv' (2 * k + 2) hR_pos
    (fun w hw => re_div_pow_pos_small_q hv hq4 (2 * k + 2) (by
      rw [← hR_eq]; simpa [Metric.mem_sphere] using hw))
  -- Construct 2*(k+1) = 2*k+2 distinct real zeros in (-R, 0) via IVT!
  let F : ℝ → ℝ := fun x => (partialTheta (q ^ 4) (x : ℂ)).re
  have hF_cont : Continuous F :=
    Complex.continuous_re.comp ((differentiable_partialTheta hv hv').continuous.comp Complex.continuous_ofReal)
  have hzero_in_ivl : ∀ (a b : ℝ), a < b → (F a < 0 ∧ 0 < F b ∨ 0 < F a ∧ F b < 0) →
      ∃ x : ℝ, a < x ∧ x < b ∧ partialTheta (q ^ 4) (x : ℂ) = 0 := by
    intro a b hab hsign
    have h0_mem : (0 : ℝ) ∈ Set.Icc (F a) (F b) ∨ (0 : ℝ) ∈ Set.Icc (F b) (F a) := by
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.le, h2.le⟩
      · exact Or.inr ⟨h2.le, h1.le⟩
    obtain ⟨x, hx_mem, hFx⟩ : ∃ x ∈ Set.Icc a b, F x = 0 := by
      rcases h0_mem with h | h
      · exact intermediate_value_Icc hab.le hF_cont.continuousOn h
      · exact intermediate_value_Icc' hab.le hF_cont.continuousOn h
    have hxa : a < x := lt_of_le_of_ne hx_mem.1 (by rintro rfl; rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)
    have hxb : x < b := lt_of_le_of_ne hx_mem.2 (by rintro rfl; rcases hsign with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith)
    refine ⟨x, hxa, hxb, ?_⟩
    rw [partialTheta_real_eq]
    have hEq : F x = ∑' j : ℕ, (q ^ 4) ^ (j * (j + 1) / 2) * x ^ j := by
      dsimp [F]; rw [partialTheta_real_eq, Complex.ofReal_re]
    rw [← hEq, hFx, Complex.ofReal_zero]
  have hex_odd : ∀ j : ℕ, ∃ x : ℝ,
      -(q⁻¹ ^ (8 * j + 5)) < x ∧ x < -(q⁻¹ ^ (8 * j + 4)) ∧ partialTheta (q ^ 4) (x : ℂ) = 0 := by
    intro j
    apply hzero_in_ivl _ _ (neg_lt_neg (pow_lt_pow_right₀ hqinv_gt1 (by omega)))
    refine Or.inl ⟨partialTheta_neg_quarter_neg hq hq4 j (Or.inl rfl), ?_⟩
    have hEq : (q ^ 4)⁻¹ ^ (2 * j + 1) = q⁻¹ ^ (8 * j + 4) := by
      rw [inv_pow, inv_pow, ← pow_mul, show 4 * (2 * j + 1) = 8 * j + 4 by omega]
    dsimp [F]; rw [← hEq]
    exact partialTheta_neg_pow_pos hv hv' (by omega)
  have hex_even : ∀ j : ℕ, ∃ x : ℝ,
      -(q⁻¹ ^ (8 * j + 8)) < x ∧ x < -(q⁻¹ ^ (8 * j + 7)) ∧ partialTheta (q ^ 4) (x : ℂ) = 0 := by
    intro j
    apply hzero_in_ivl _ _ (neg_lt_neg (pow_lt_pow_right₀ hqinv_gt1 (by omega)))
    refine Or.inr ⟨?_, partialTheta_neg_quarter_neg hq hq4 j (Or.inr rfl)⟩
    have hEq : (q ^ 4)⁻¹ ^ (2 * j + 2) = q⁻¹ ^ (8 * j + 8) := by
      rw [inv_pow, inv_pow, ← pow_mul, show 4 * (2 * j + 2) = 8 * j + 8 by omega]
    dsimp [F]; rw [← hEq]
    exact partialTheta_neg_pow_pos hv hv' (by omega)
  choose ξ₁ hξ₁ using hex_odd
  choose ξ₂ hξ₂ using hex_even
  -- Collect these 2*(k+1) distinct zeros into a Finset S ⊆ L.toFinset!
  classical
  let g : Fin (2 * (k + 1)) → ℂ := fun i =>
    if i.val % 2 = 0 then (ξ₁ (i.val / 2) : ℂ) else (ξ₂ (i.val / 2) : ℂ)
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ h
    have hr : (g i₁).re = (g i₂).re := congrArg Complex.re h
    -- All intervals (-(q⁻¹^(8j+5)), -(q⁻¹^(8j+4))) and (-(q⁻¹^(8j+8)), -(q⁻¹^(8j+7))) are strictly disjoint!
    have hbounds : ∀ i : Fin (2 * (k + 1)),
        let m := if i.val % 2 = 0 then 8 * (i.val / 2) + 4 else 8 * (i.val / 2) + 7;
        -(q⁻¹ ^ (m + 1)) < (g i).re ∧ (g i).re < -(q⁻¹ ^ m) := by
      intro i
      dsimp [g]
      split_ifs with h0
      · exact ⟨by simpa [show 8 * (i.val / 2) + 4 + 1 = 8 * (i.val / 2) + 5 by omega] using (hξ₁ (i.val / 2)).1,
          by simpa using (hξ₁ (i.val / 2)).2.1⟩
      · exact ⟨by simpa [show 8 * (i.val / 2) + 7 + 1 = 8 * (i.val / 2) + 8 by omega] using (hξ₂ (i.val / 2)).1,
          by simpa using (hξ₂ (i.val / 2)).2.1⟩
    let m₁ := if i₁.val % 2 = 0 then 8 * (i₁.val / 2) + 4 else 8 * (i₁.val / 2) + 7
    let m₂ := if i₂.val % 2 = 0 then 8 * (i₂.val / 2) + 4 else 8 * (i₂.val / 2) + 7
    have hb1 := hbounds i₁
    have hb2 := hbounds i₂
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : m₁ + 1 ≤ m₂ := by omega
        have hpow : q⁻¹ ^ (m₁ + 1) ≤ q⁻¹ ^ m₂ := pow_le_pow_right₀ hqinv_gt1.le hle
        linarith [hb1.1, hb2.2]
      · have hle : m₂ + 1 ≤ m₁ := by omega
        have hpow : q⁻¹ ^ (m₂ + 1) ≤ q⁻¹ ^ m₁ := pow_le_pow_right₀ hqinv_gt1.le hle
        linarith [hb2.1, hb1.2]
    ext
    dsimp [m₁, m₂] at hm_eq
    split_ifs at hm_eq <;> omega
  let S : Finset ℂ := Finset.univ.image g
  have hS_card : S.card = 2 * k + 2 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]; omega
  have hS_sub : S ⊆ L.toFinset := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    rw [List.mem_toFinset]
    have hlt_R : ‖g i‖ < R := by
      dsimp [g, R]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [(hξ₁ (i.val / 2)).2.1, pow_pos (inv_pos.mpr hq) (8 * (i.val / 2) + 4)])]
        have h1 : -(ξ₁ (i.val / 2)) < q⁻¹ ^ (8 * (i.val / 2) + 5) := by linarith [(hξ₁ (i.val / 2)).1]
        exact h1.trans (pow_lt_pow_right₀ hqinv_gt1 (by omega))
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [(hξ₂ (i.val / 2)).2.1, pow_pos (inv_pos.mpr hq) (8 * (i.val / 2) + 7)])]
        have h1 : -(ξ₂ (i.val / 2)) < q⁻¹ ^ (8 * (i.val / 2) + 8) := by linarith [(hξ₂ (i.val / 2)).1]
        exact h1.trans (pow_lt_pow_right₀ hqinv_gt1 (by omega))
    refine (hL_iff (g i) hlt_R).mp ?_
    dsimp [g]; split_ifs
    · exact (hξ₁ (i.val / 2)).2.2
    · exact (hξ₂ (i.val / 2)).2.2
  have hS_eq : S = L.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, ← hL_len]; exact List.toFinset_card_le L)
  -- Both (-(q * y^2)  - ℂ) and (-(q⁻¹ * y^2)  - ℂ) are in L.toFinset = S!
  have hw1_mem : ((-(q * y ^ 2) : ℝ) : ℂ) ∈ S := by
    rw [hS_eq, List.mem_toFinset]
    refine (hL_iff _ ?_).mp hz1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith [sq_pos_of_ne_zero hy0]), neg_neg]
    have hq_lt_qinv : q < q⁻¹ := hq'.trans hqinv_gt1
    exact (mul_lt_mul_of_pos_right hq_lt_qinv (sq_pos_of_ne_zero hy0)).trans hk
  have hw2_mem : ((-(q⁻¹ * y ^ 2) : ℝ) : ℂ) ∈ S := by
    rw [hS_eq, List.mem_toFinset]
    refine (hL_iff _ ?_).mp hz2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith [inv_pos.mpr hq, sq_pos_of_ne_zero hy0]), neg_neg]
    exact hk
  obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hw1_mem
  obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hw2_mem
  -- Extract exponent intervals for q * y^2 and q⁻¹ * y^2!
  let m₁ : ℕ := if i₁.val % 2 = 0 then 8 * (i₁.val / 2) + 4 else 8 * (i₁.val / 2) + 7
  let m₂ : ℕ := if i₂.val % 2 = 0 then 8 * (i₂.val / 2) + 4 else 8 * (i₂.val / 2) + 7
  have h1_ivl : q⁻¹ ^ m₁ < q * y ^ 2 ∧ q * y ^ 2 < q⁻¹ ^ (m₁ + 1) := by
    have hre := congrArg Complex.re hi₁
    dsimp [g, m₁] at hre ⊢
    split_ifs at hre ⊢
    · have := hξ₁ (i₁.val / 2); simp at hre; constructor <;> linarith [this.1, this.2.1]
    · have := hξ₂ (i₁.val / 2); simp at hre; constructor <;> linarith [this.1, this.2.1]
  have h2_ivl : q⁻¹ ^ m₂ < q⁻¹ * y ^ 2 ∧ q⁻¹ * y ^ 2 < q⁻¹ ^ (m₂ + 1) := by
    have hre := congrArg Complex.re hi₂
    dsimp [g, m₂] at hre ⊢
    split_ifs at hre ⊢
    · have := hξ₁ (i₂.val / 2); simp at hre; constructor <;> linarith [this.1, this.2.1]
    · have := hξ₂ (i₂.val / 2); simp at hre; constructor <;> linarith [this.1, this.2.1]
  -- Multiply h1_ivl by q⁻¹ ^ 2 > 0 - q⁻¹^(m₁+2) < q⁻¹ * y^2 < q⁻¹^(m₁+3)!
  have hrel : q⁻¹ ^ 2 * (q * y ^ 2) = q⁻¹ * y ^ 2 := by
    field_simp [hq.ne']
  have h1_shifted : q⁻¹ ^ (m₁ + 2) < q⁻¹ * y ^ 2 ∧ q⁻¹ * y ^ 2 < q⁻¹ ^ (m₁ + 3) := by
    have hpos2 : 0 < q⁻¹ ^ 2 := pow_pos (inv_pos.mpr hq) 2
    constructor
    · rw [← hrel, pow_add, mul_comm (q⁻¹ ^ m₁)]; exact mul_lt_mul_of_pos_left h1_ivl.1 hpos2
    · rw [← hrel, show m₁ + 3 = (m₁ + 1) + 2 by omega, pow_add, mul_comm (q⁻¹ ^ (m₁ + 1))]
      exact mul_lt_mul_of_pos_left h1_ivl.2 hpos2
  -- Therefore m₁ + 2 < m₂ + 1 and m₂ < m₁ + 3, so m₁ + 2 = m₂ — impossible mod 8!
  have hlt1 : m₁ + 2 < m₂ + 1 := (pow_lt_pow_iff_right₀ hqinv_gt1).mp (h1_shifted.1.trans h2_ivl.2)
  have hlt2 : m₂ < m₁ + 3 := (pow_lt_pow_iff_right₀ hqinv_gt1).mp (h2_ivl.1.trans h1_shifted.2)
  have heq_m : m₁ + 2 = m₂ := by omega
  dsimp [m₁, m₂] at heq_m
  split_ifs at heq_m <;> omega

/-- Joint continuity of `partialTheta` and its `z`-derivative on `(0, 1) × ℂ` (restricted to
compact boxes `[a, b] × closedBall 0 R`). -/
private lemma continuousOn_partialTheta_and_deriv {q₁ q₂ R : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : q₂ < 1) (hR : 0 ≤ R) :
    ContinuousOn (fun p : ℝ × ℂ => partialTheta p.1 p.2)
      (Set.Icc q₁ q₂ ×ˢ Metric.closedBall (0 : ℂ) R) ∧
    ContinuousOn (fun p : ℝ × ℂ => deriv (partialTheta p.1) p.2)
      (Set.Icc q₁ q₂ ×ˢ Metric.closedBall (0 : ℂ) R) := by
  by_cases hle : q₁ ≤ q₂
  · have hq₂_pos : 0 < q₂ := lt_of_lt_of_le hq₁ hle
    let K : Set (ℝ × ℂ) := Set.Icc q₁ q₂ ×ˢ Metric.closedBall (0 : ℂ) R
    constructor
    · -- Uniform convergence of partialTheta on K dominated by ∑ q₂^(j(j+1)/2) R^j
      have hdom : Summable (fun j : ℕ => q₂ ^ (j * (j + 1) / 2) * R ^ j) := by
        have h := (summable_term hq₂_pos hq₂ (R : ℂ)).norm
        refine h.congr fun j => ?_
        simp [term, abs_of_pos hq₂_pos, abs_of_nonneg hR]
      have hcont_sub : Continuous (fun p : K => ∑' j : ℕ, (p.1.1 : ℂ) ^ (j * (j + 1) / 2) * p.1.2 ^ j) := by
        refine continuous_tsum (fun j => ?_) hdom (fun j p => ?_)
        · exact ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)).pow _).mul
            ((continuous_snd.comp continuous_subtype_val).pow _)
        · have hp1 : 0 ≤ p.1.1 ∧ p.1.1 ≤ q₂ := ⟨(hq₁.trans_le p.2.1.1).le, p.2.1.2⟩
          have hp2 : ‖p.1.2‖ ≤ R := by simpa [Metric.mem_closedBall] using p.2.2
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp1.1]
          exact mul_le_mul (pow_le_pow_left₀ hp1.1 hp1.2 _) (pow_le_pow_left₀ (norm_nonneg _) hp2 _)
            (pow_nonneg (norm_nonneg _) _) (pow_nonneg hq₂_pos.le _)
      exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
    · -- Uniform convergence of deriv (partialTheta p.1) p.2 on K
      have hdom := summable_deriv_term hq₂_pos hq₂ R hR
      have hcont_sub : Continuous (fun p : K =>
          ∑' j : ℕ, (p.1.1 : ℂ) ^ (j * (j + 1) / 2) * ((j : ℂ) * p.1.2 ^ (j - 1))) := by
        refine continuous_tsum (fun j => ?_) hdom (fun j p => ?_)
        · exact ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)).pow _).mul
            (continuous_const.mul ((continuous_snd.comp continuous_subtype_val).pow _))
        · have hp1 : 0 ≤ p.1.1 ∧ p.1.1 ≤ q₂ := ⟨(hq₁.trans_le p.2.1.1).le, p.2.1.2⟩
          have hp2 : ‖p.1.2‖ ≤ R := by simpa [Metric.mem_closedBall] using p.2.2
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp1.1,
            Complex.norm_natCast]
          have h1 : p.1.1 ^ (j * (j + 1) / 2) ≤ q₂ ^ (j * (j + 1) / 2) := pow_le_pow_left₀ hp1.1 hp1.2 _
          have h2 : ‖p.1.2‖ ^ (j - 1) ≤ R ^ (j - 1) := pow_le_pow_left₀ (norm_nonneg _) hp2 _
          have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (j : ℝ) by positivity)
          have h4 := mul_le_mul h1 h3 (by positivity) (by positivity)
          linarith
      have hEq : K.domRestrict (fun p : ℝ × ℂ => deriv (partialTheta p.1) p.2) =
          fun p : K => ∑' j : ℕ, (p.1.1 : ℂ) ^ (j * (j + 1) / 2) * ((j : ℂ) * p.1.2 ^ (j - 1)) := by
        ext p
        exact (hasDerivAt_partialTheta (hq₁.trans_le p.2.1.1) (p.2.1.2.trans_lt hq₂) p.1.2).deriv
      exact continuousOn_iff_continuous_domRestrict.mpr (hEq.symm ▸ hcont_sub)
  · have hemp : Set.Icc q₁ q₂ = ∅ := Set.Icc_eq_empty hle
    simp [hemp]

/-- Theorem 2(2) (Kostov arXiv:2501.15866): for `q ∈ (0, (1/5)^(1/4)]`, `partialTheta q` has no
zeros in the closed right half-plane `0 ≤ z.re`. -/
private theorem theorem2_part2 :
    ∀ (q : ℝ), 0 < q → q ≤ (1 / 5 : ℝ) ^ (1 / 4 : ℝ) → ∀ z : ℂ,
      0 ≤ z.re → partialTheta q z ≠ 0 := by
  intro q hq hq_ub z hre
  let qmax : ℝ := (1 / 5 : ℝ) ^ (1 / 4 : ℝ)
  have hqmax_pow : qmax ^ 4 = 1 / 5 := by
    dsimp [qmax]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hqmax_lt1 : qmax < 1 := by
    by_contra h; push Not at h
    have : (1 : ℝ) ^ 4 ≤ qmax ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    rw [hqmax_pow] at this; norm_num at this
  have hqmax_gt : (1 / 9 : ℝ) < qmax := by
    by_contra h; push Not at h
    have : qmax ^ 4 ≤ (1 / 9 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h 4
    rw [hqmax_pow] at this; norm_num at this
  rcases le_or_gt q (1 / 9) with hq9 | hq9
  · intro hzero
    have b := small hq hq9 z hre
    norm_num [hzero] at b
  · have hq' : q < 1 := hq_ub.trans_lt hqmax_lt1
    by_cases hz5 : 5 ≤ ‖z‖
    · exact large_q_bound hq hq' hq9.le hre hz5
    · push Not at hz5
      -- z lies in the rectangle [0, 5] × [-5, 5]!
      have hz_rect : z ∈ Set.Icc (0 : ℝ) 5 ×ℂ Set.Icc (-5 : ℝ) 5 := by
        have hre_le : z.re ≤ 5 := (Complex.re_le_norm z).trans hz5.le
        have him_le : |z.im| ≤ 5 := (Complex.abs_im_le_norm z).trans hz5.le
        exact ⟨⟨hre, hre_le⟩, abs_le.mp him_le⟩
      -- For every p ∈ [1/9, qmax], partialTheta p has no zeros on the boundary of [0, 5] × [-5, 5]!
      have hbdy : ∀ p ∈ Set.Icc (1 / 9 : ℝ) qmax,
          ∀ w : ℂ, w ∈ Set.Icc (0 : ℝ) 5 ×ℂ Set.Icc (-5 : ℝ) 5 →
            (w.re = 0 ∨ w.re = 5 ∨ w.im = -5 ∨ w.im = 5) → partialTheta p w ≠ 0 := by
        intro p hp w hw hside
        have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
        have hp_lt1 : p < 1 := hp.2.trans_lt hqmax_lt1
        have hp4 : p ^ 4 ≤ 1 / 5 := by
          calc p ^ 4 ≤ qmax ^ 4 := pow_le_pow_left₀ hp_pos.le hp.2 4
            _ = 1 / 5 := hqmax_pow
        rcases hside with h0 | h5 | hm5 | hp5
        · have hw_eq : w = (w.im : ℂ) * I := by apply Complex.ext <;> simp [h0]
          rw [hw_eq]
          exact no_imag_zeros hp_pos hp4 w.im
        · apply large_q_bound hp_pos hp_lt1 hp.1 hw.1.1
          calc (5 : ℝ) = w.re := h5.symm
            _ ≤ ‖w‖ := Complex.re_le_norm w
        · apply large_q_bound hp_pos hp_lt1 hp.1 hw.1.1
          calc (5 : ℝ) = |w.im| := by rw [hm5]; norm_num
            _ ≤ ‖w‖ := Complex.abs_im_le_norm w
        · apply large_q_bound hp_pos hp_lt1 hp.1 hw.1.1
          calc (5 : ℝ) = |w.im| := by rw [hp5]; norm_num
            _ ≤ ‖w‖ := Complex.abs_im_le_norm w
      -- Define N(p) = Re(rectBoundaryIntegral (deriv / f) 0 5 (-5) 5 / (2πi)) on [1/9, qmax]
      let N : ℝ → ℝ := fun p =>
        (rectBoundaryIntegral (fun w => deriv (partialTheta p) w / partialTheta p w) 0 5 (-5) 5 /
          (2 * Real.pi * I)).re
      have hN_nat : ∀ p ∈ Set.Icc (1 / 9 : ℝ) qmax,
          ∃ L : List ℂ,
            (∀ w ∈ L, w ∈ Set.Icc (0 : ℝ) 5 ×ℂ Set.Icc (-5 : ℝ) 5) ∧
            (∀ w ∈ Set.Icc (0 : ℝ) 5 ×ℂ Set.Icc (-5 : ℝ) 5, partialTheta p w = 0 ↔ w ∈ L) ∧
            N p = (L.length : ℝ) := by
        intro p hp
        have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
        have hp_lt1 : p < 1 := hp.2.trans_lt hqmax_lt1
        obtain ⟨L, hLint_mem, hLiff, hLint⟩ := rectBoundaryIntegral_logDeriv_eq_card
          (differentiable_partialTheta hp_pos hp_lt1) (by norm_num : (0 : ℝ) < 5)
          (by norm_num : (-5 : ℝ) < 5) (hbdy p hp)
        refine ⟨L, fun w hw => by
          have := hLint_mem w hw; exact ⟨⟨this.1.le, this.2.1.le⟩, ⟨this.2.2.1.le, this.2.2.2.le⟩⟩,
          hLiff, ?_⟩
        dsimp [N]
        have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', Complex.I_ne_zero]
        rw [hLint, mul_div_cancel_left₀ _ h2piI]
        simp
      -- N is continuous on Icc (1/9) qmax!
      have hN_cont : ContinuousOn N (Set.Icc (1 / 9 : ℝ) qmax) := by
        have ⟨hc1, hc2⟩ := continuousOn_partialTheta_and_deriv (by norm_num : (0 : ℝ) < 1 / 9) hqmax_lt1
          (by norm_num : (0 : ℝ) ≤ 10)
        -- Helper - edge continuity via continuous_parametric_intervalIntegral_of_continuous'
        have hedge_h : ∀ y₀ : ℝ, (y₀ = -5 ∨ y₀ = 5) →
            ContinuousOn (fun p : ℝ => ∫ x : ℝ in (0 : ℝ)..5,
              deriv (partialTheta p) (↑x + ↑y₀ * I) / partialTheta p (↑x + ↑y₀ * I))
              (Set.Icc (1 / 9 : ℝ) qmax) := by
          intro y₀ hy₀
          rw [continuousOn_iff_continuous_domRestrict]
          -- Clamp x to [0, 5] so integrand is globally continuous on Icc(1/9, qmax) × ℝ!
          let clamp : ℝ → ℝ := fun x => max 0 (min 5 x)
          have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc (0 : ℝ) 5 := fun x =>
            ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
          have hclamp_eq : ∀ x ∈ Set.uIcc (0 : ℝ) 5, clamp x = x := by
            intro x hx; rw [Set.uIcc_of_le (by norm_num)] at hx
            dsimp [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
          let g : (Set.Icc (1 / 9 : ℝ) qmax) → ℝ → ℂ := fun p x =>
            deriv (partialTheta p.1) (↑(clamp x) + ↑y₀ * I) / partialTheta p.1 (↑(clamp x) + ↑y₀ * I)
          have hg_cont : Continuous (Function.uncurry g) := by
            have hmap : Continuous (fun qx : (Set.Icc (1 / 9 : ℝ) qmax) × ℝ =>
                (qx.1.1, (↑(clamp qx.2) : ℂ) + ↑y₀ * I)) :=
              (continuous_subtype_val.comp continuous_fst).prodMk
                ((Complex.continuous_ofReal.comp ((continuous_const.max (continuous_const.min continuous_snd)))).add
                  continuous_const)
            have hmaps_to : ∀ qx : (Set.Icc (1 / 9 : ℝ) qmax) × ℝ,
                (qx.1.1, (↑(clamp qx.2) : ℂ) + ↑y₀ * I) ∈
                  Set.Icc (1 / 9 : ℝ) qmax ×ˢ Metric.closedBall (0 : ℂ) 10 := by
              intro qx
              refine ⟨qx.1.2, ?_⟩
              simp only [Metric.mem_closedBall, dist_zero_right]
              have hc := hclamp_mem qx.2
              have h1 : ‖(↑(clamp qx.2) : ℂ)‖ ≤ 5 := by
                rw [Complex.norm_real, Real.norm_of_nonneg hc.1]; exact hc.2
              have h2 : ‖(↑y₀ : ℂ) * I‖ = 5 := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
                rcases hy₀ with rfl | rfl <;> norm_num
              linarith [norm_add_le (↑(clamp qx.2) : ℂ) (↑y₀ * I)]
            have hnum : Continuous (fun qx : (Set.Icc (1 / 9 : ℝ) qmax) × ℝ =>
                deriv (partialTheta qx.1.1) (↑(clamp qx.2) + ↑y₀ * I)) :=
              hc2.comp_continuous hmap hmaps_to
            have hden : Continuous (fun qx : (Set.Icc (1 / 9 : ℝ) qmax) × ℝ =>
                partialTheta qx.1.1 (↑(clamp qx.2) + ↑y₀ * I)) :=
              hc1.comp_continuous hmap hmaps_to
            refine hnum.div hden fun qx => ?_
            have hc := hclamp_mem qx.2
            refine hbdy qx.1.1 qx.1.2 _ ⟨by simpa using hc, by rcases hy₀ with rfl | rfl <;> simp⟩ ?_
            rcases hy₀ with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl (by simp)))
            · exact Or.inr (Or.inr (Or.inr (by simp)))
          have hcont_g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg_cont 0 5
          refine hcont_g.congr fun p => ?_
          exact intervalIntegral.integral_congr fun x hx => by dsimp [g]; rw [hclamp_eq x hx]
        have hedge_v : ∀ x₀ : ℝ, (x₀ = 0 ∨ x₀ = 5) →
            ContinuousOn (fun p : ℝ => ∫ y : ℝ in (-5 : ℝ)..5,
              deriv (partialTheta p) (↑x₀ + ↑y * I) / partialTheta p (↑x₀ + ↑y * I))
              (Set.Icc (1 / 9 : ℝ) qmax) := by
          intro x₀ hx₀
          rw [continuousOn_iff_continuous_domRestrict]
          let clamp : ℝ → ℝ := fun y => max (-5) (min 5 y)
          have hclamp_mem : ∀ y : ℝ, clamp y ∈ Set.Icc (-5 : ℝ) 5 := fun y =>
            ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
          have hclamp_eq : ∀ y ∈ Set.uIcc (-5 : ℝ) 5, clamp y = y := by
            intro y hy; rw [Set.uIcc_of_le (by norm_num)] at hy
            dsimp [clamp]; rw [min_eq_right hy.2, max_eq_right hy.1]
          let g : (Set.Icc (1 / 9 : ℝ) qmax) → ℝ → ℂ := fun p y =>
            deriv (partialTheta p.1) (↑x₀ + ↑(clamp y) * I) / partialTheta p.1 (↑x₀ + ↑(clamp y) * I)
          have hg_cont : Continuous (Function.uncurry g) := by
            have hmap : Continuous (fun qy : (Set.Icc (1 / 9 : ℝ) qmax) × ℝ =>
                (qy.1.1, (↑x₀ : ℂ) + (↑(clamp qy.2) : ℂ) * I)) :=
              (continuous_subtype_val.comp continuous_fst).prodMk
                (continuous_const.add ((Complex.continuous_ofReal.comp
                  (continuous_const.max (continuous_const.min continuous_snd))).mul continuous_const))
            have hmaps_to : ∀ qy : (Set.Icc (1 / 9 : ℝ) qmax) × ℝ,
                (qy.1.1, (↑x₀ : ℂ) + (↑(clamp qy.2) : ℂ) * I) ∈
                  Set.Icc (1 / 9 : ℝ) qmax ×ˢ Metric.closedBall (0 : ℂ) 10 := by
              intro qy
              refine ⟨qy.1.2, ?_⟩
              simp only [Metric.mem_closedBall, dist_zero_right]
              have hc := hclamp_mem qy.2
              have h1 : ‖(↑x₀ : ℂ)‖ ≤ 5 := by
                rw [Complex.norm_real, Real.norm_eq_abs]; rcases hx₀ with rfl | rfl <;> norm_num
              have h2 : ‖(↑(clamp qy.2) : ℂ) * I‖ ≤ 5 := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
                exact abs_le.mpr hc
              linarith [norm_add_le (↑x₀ : ℂ) ((↑(clamp qy.2) : ℂ) * I)]
            have hnum := hc2.comp_continuous hmap hmaps_to
            have hden := hc1.comp_continuous hmap hmaps_to
            refine hnum.div hden fun qy => ?_
            have hc := hclamp_mem qy.2
            refine hbdy qy.1.1 qy.1.2 _ ⟨by rcases hx₀ with rfl | rfl <;> simp, by simpa using hc⟩ ?_
            rcases hx₀ with rfl | rfl
            · exact Or.inl (by simp)
            · exact Or.inr (Or.inl (by simp))
          have hcont_g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg_cont (-5) 5
          refine hcont_g.congr fun p => ?_
          exact intervalIntegral.integral_congr fun y hy => by dsimp [g]; rw [hclamp_eq y hy]
        have hrect_cont : ContinuousOn (fun p : ℝ =>
            rectBoundaryIntegral (fun w => deriv (partialTheta p) w / partialTheta p w) 0 5 (-5) 5)
            (Set.Icc (1 / 9 : ℝ) qmax) := by
          unfold rectBoundaryIntegral
          exact (((hedge_h (-5) (Or.inl rfl)).sub (hedge_h 5 (Or.inr rfl))).add
            (continuousOn_const.mul (hedge_v 5 (Or.inr rfl)))).sub
            (continuousOn_const.mul (hedge_v 0 (Or.inl rfl)))
        exact Complex.continuous_re.comp_continuousOn (hrect_cont.div_const _)
      -- At p = 1/9, N(1/9) = 0 (since small gives no zeros in Re ≥ 0)!
      have hN_start : N (1 / 9) = 0 := by
        obtain ⟨L0, hL0_mem, hL0_iff, hN0⟩ := hN_nat (1 / 9) ⟨le_rfl, hqmax_gt.le⟩
        have hL0_nil : L0 = [] := by
          cases L0 with
          | nil => rfl
          | cons w rest =>
            exfalso
            have hw_rect := hL0_mem w (List.mem_cons_self ..)
            have h0 := (hL0_iff w hw_rect).mpr (List.mem_cons_self ..)
            have b := small (by norm_num : (0 : ℝ) < 1 / 9) le_rfl w hw_rect.1.1
            norm_num [h0] at b
        rw [hN0, hL0_nil]; simp
      -- At p = q, N q = 0 by IVT!
      have hN_q : N q = 0 := by
        obtain ⟨Lq, _, _, hNq⟩ := hN_nat q ⟨hq9.le, hq_ub⟩
        by_contra hne0
        have hge1 : (1 : ℝ) ≤ N q := by
          rw [hNq]
          have hpos : 1 ≤ Lq.length := Nat.pos_of_ne_zero (fun h => hne0 (by rw [hNq, h]; simp))
          exact_mod_cast hpos
        have hmid : (1 / 2 : ℝ) ∈ Set.Icc (N (1 / 9)) (N q) := by rw [hN_start]; constructor <;> linarith
        obtain ⟨p, hp_mem, hNp⟩ := intermediate_value_Icc hq9.le
          (hN_cont.mono (Set.Icc_subset_Icc le_rfl hq_ub)) hmid
        obtain ⟨Lp, _, _, hNp_nat⟩ := hN_nat p ⟨hp_mem.1, hp_mem.2.trans hq_ub⟩
        rw [hNp_nat] at hNp
        have h2 : (2 : ℝ) * (Lp.length : ℝ) = 1 := by linarith
        have h2n : 2 * Lp.length = 1 := by exact_mod_cast h2
        omega
      obtain ⟨Lq, _, hLq_iff, hNq⟩ := hN_nat q ⟨hq9.le, hq_ub⟩
      have hLq_nil : Lq = [] := by
        have h0 : (Lq.length : ℝ) = 0 := hNq.symm.trans hN_q
        have h0n : Lq.length = 0 := by exact_mod_cast h0
        exact List.eq_nil_of_length_eq_zero h0n
      intro hzero
      have hmem := (hLq_iff z hz_rect).mp hzero
      rw [hLq_nil] at hmem
      simp at hmem


-- ============================================================================
-- Section 5 - Theorem 2(1) (sharpness of the outer radius exp(π / 2))
-- ============================================================================

/-- Lower bound on `‖exp α - 1‖` for `7/10 ≤ ‖α‖ ≤ 12/10`. -/
private lemma norm_exp_sub_one_ge {α : ℂ} (hlo : 7 / 10 ≤ ‖α‖) (hhi : ‖α‖ ≤ 12 / 10) :
    1 / 10 ≤ ‖Complex.exp α - 1‖ := by
  by_cases hre : 1 / 5 ≤ |α.re|
  · have h1 : |Real.exp α.re - 1| ≤ ‖Complex.exp α - 1‖ := by
      have := abs_norm_sub_norm_le (Complex.exp α) 1
      simpa [Complex.norm_exp] using this
    rcases le_or_gt 0 α.re with hr | hr
    · have hre' : 1 / 5 ≤ α.re := by rwa [abs_of_nonneg hr] at hre
      have hexp : 1 + 1 / 5 ≤ Real.exp α.re := by
        linarith [Real.add_one_le_exp α.re]
      have habs : Real.exp α.re - 1 ≤ |Real.exp α.re - 1| := le_abs_self _
      linarith
    · have hre' : α.re ≤ -(1 / 5) := by
        rw [abs_of_neg hr] at hre; linarith
      have hexp_inv : Real.exp (1 / 5) ≥ 1 + 1 / 5 := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
      have hexp : Real.exp α.re ≤ 5 / 6 := by
        calc Real.exp α.re ≤ Real.exp (-(1 / 5)) := Real.exp_le_exp.mpr hre'
          _ = (Real.exp (1 / 5))⁻¹ := Real.exp_neg _
          _ ≤ (6 / 5)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
          _ = 5 / 6 := by norm_num
      have habs : 1 - Real.exp α.re ≤ |Real.exp α.re - 1| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
  · push Not at hre
    have him_sq : (6 / 10 : ℝ) ^ 2 ≤ α.im ^ 2 := by
      have hns : α.re ^ 2 + α.im ^ 2 = ‖α‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hre_sq : α.re ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre.le 2
      have hnorm_sq : (7 / 10 : ℝ) ^ 2 ≤ ‖α‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
      nlinarith
    have him_ge : 6 / 10 ≤ |α.im| := by
      have : (6 / 10 : ℝ) ^ 2 ≤ |α.im| ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg α.im]
    have him_le : |α.im| ≤ Real.pi / 2 := by
      have h1 : |α.im| ≤ ‖α‖ := Complex.abs_im_le_norm α
      linarith [Real.pi_gt_three]
    have hsin_abs : |Real.sin α.im| = Real.sin |α.im| := by
      rcases le_or_gt 0 α.im with h | h
      · have hle : α.im ≤ Real.pi := by rw [abs_of_nonneg h] at him_le; linarith [Real.pi_pos]
        rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hle)]
      · have hle : -α.im ≤ Real.pi := by rw [abs_of_neg h] at him_le; linarith [Real.pi_pos]
        have hpos : 0 ≤ Real.sin (-α.im) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
        rw [abs_of_neg h, ← neg_neg (Real.sin α.im), ← Real.sin_neg, abs_neg, abs_of_nonneg hpos]
    have hsin : 2 / Real.pi * |α.im| ≤ |Real.sin α.im| := by
      rw [hsin_abs]
      exact Real.mul_le_sin (abs_nonneg α.im) him_le
    have hsin_lb : 1 / 3 ≤ |Real.sin α.im| := by
      have hpi : Real.pi < 32 / 10 := by linarith [Real.pi_lt_d2]
      have h1 : 1 / 3 ≤ 2 / Real.pi * (6 / 10) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
      have h2 : 2 / Real.pi * (6 / 10) ≤ 2 / Real.pi * |α.im| :=
        mul_le_mul_of_nonneg_left him_ge (by positivity)
      linarith
    have hexp_re : 1 / 2 ≤ Real.exp α.re := by
      have hre_lb : -(1 / 5 : ℝ) ≤ α.re := (abs_le.mp hre.le).1
      calc (1 / 2 : ℝ) ≤ 1 - 1 / 5 := by norm_num
        _ ≤ Real.exp (-(1 / 5)) := by linarith [Real.add_one_le_exp (-(1 / 5) : ℝ)]
        _ ≤ Real.exp α.re := Real.exp_le_exp.mpr hre_lb
    have him_norm : Real.exp α.re * |Real.sin α.im| ≤ ‖Complex.exp α - 1‖ := by
      have h := Complex.abs_im_le_norm (Complex.exp α - 1)
      simpa [Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos α.re)] using h
    nlinarith

/-- Poisson summation for `partialTheta (exp (-a)) (exp w)` when `a > 0`, `w.re ∈ [1/2, π/2]`,
`w.im ∈ [0, π/2]`. -/
private lemma partialTheta_poisson_decomp {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 4)
    {w : ℂ} (hre0 : 1 / 2 ≤ w.re) (hre1 : w.re ≤ Real.pi / 2)
    (him0 : 0 ≤ w.im) (him1 : w.im ≤ Real.pi / 2) :
    ∃ R_pois : ℂ,
      partialTheta (Real.exp (-a)) (Complex.exp w) =
        ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) *
          Complex.exp ((w - (a : ℂ) / 2) ^ 2 / (2 * (a : ℂ))) +
        R_pois -
        (∑' m : ℕ, ((Real.exp (-a * ((m : ℝ) * ((m : ℝ) + 1) / 2)) : ℝ) : ℂ) *
          Complex.exp (-((m + 1 : ℕ) : ℂ) * w)) ∧
      ‖R_pois‖ ≤ 2 * Real.sqrt (2 * Real.pi / a) * (Real.exp (-9 / a) / (1 - Real.exp (-9 / a))) := by
  let q : ℝ := Real.exp (-a)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let z : ℂ := Complex.exp w
  let u : ℂ := w - (a : ℂ) / 2
  have hpos_eq : ∀ n : ℕ, bilateralTerm a u n = term q z n := by
    intro n
    have ht : (2 : ℂ) * (↑(n * (n + 1) / 2) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
      exact_mod_cast triangle_twice n
    rw [bilateralTerm, term, Int.cast_natCast]
    dsimp [q, z, u]
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination ((a : ℂ) / 2) * ht
  have hneg_eq : ∀ m : ℕ, bilateralTerm a u (-(m + 1 : ℤ)) =
      ((Real.exp (-a * ((m : ℝ) * ((m : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        Complex.exp (-((m + 1 : ℕ) : ℂ) * w) := by
    intro m
    rw [bilateralTerm, Complex.ofReal_exp, ← Complex.exp_add]
    dsimp [u]
    congr 1
    push_cast; ring
  have hpos_sum : Summable (fun n : ℕ => bilateralTerm a u n) := by
    simp_rw [hpos_eq]; exact summable_term hq hq' z
  have hneg_sum : Summable (fun m : ℕ => bilateralTerm a u (-(m + 1 : ℤ))) := by
    have hnorm : ∀ m : ℕ, ‖bilateralTerm a u (-(m + 1 : ℤ))‖ ≤
        Real.exp (-1 / 2) * Real.exp (-1 / 2) ^ m := by
      intro m
      rw [hneg_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      have hre_neg : (-((m + 1 : ℕ) : ℂ) * w).re = -((m : ℝ) + 1) * w.re := by
        simp [Complex.mul_re]
      rw [hre_neg]
      apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ a * ((m : ℝ) * ((m : ℝ) + 1) / 2) := by positivity
      nlinarith
    exact (geometric_bound (C := Real.exp (-1 / 2)) (r := Real.exp (-1 / 2))
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)) hnorm).1
  let t : ℝ := a / (2 * Real.pi)
  have hπ := Real.pi_pos
  have ht : 0 < t := by dsimp [t]; positivity
  have hpois := Complex.tsum_exp_neg_quadratic (a := (t : ℂ)) (by simpa using ht)
    (u / ↑(2 * Real.pi : ℝ))
  have hleft : ∀ n : ℤ,
      Complex.exp (-↑Real.pi * (t : ℂ) * (n : ℂ) ^ 2 +
        2 * ↑Real.pi * (u / ↑(2 * Real.pi : ℝ)) * (n : ℂ)) = bilateralTerm a u n := by
    intro n
    rw [bilateralTerm]
    congr 1
    dsimp [t]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hπ.ne']
  have hright : ∀ n : ℤ,
      Complex.exp (-↑Real.pi / (t : ℂ) * ((n : ℂ) + I * (u / ↑(2 * Real.pi : ℝ))) ^ 2) =
        Complex.exp ((u - (2 * Real.pi * (n : ℝ) : ℝ) * I) ^ 2 / (2 * (a : ℂ))) := by
    intro n
    congr 1
    dsimp [t]
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    have h1 : ((n : ℂ) + I * (u / ↑(2 * Real.pi : ℝ))) =
        I * (u - (2 * Real.pi * (n : ℝ) : ℝ) * I) / ↑(2 * Real.pi : ℝ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hπ.ne']
      ring_nf; rw [hI2]; ring
    rw [h1, mul_div_assoc, mul_pow, div_pow, hI2]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hπ.ne', Complex.ofReal_ne_zero.mpr ha.ne']
  simp_rw [hleft, hright] at hpois
  have hsqrt_t : (1 : ℂ) / (t : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ht.le,
      ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv]
    congr 1; dsimp [t]; field_simp [ha.ne', hπ.ne']
  let P : ℤ → ℂ := fun n => Complex.exp ((u - (2 * Real.pi * (n : ℝ) : ℝ) * I) ^ 2 / (2 * (a : ℂ)))
  have hP_norm : ∀ n : ℤ, n ≠ 0 → ‖P n‖ ≤ Real.exp (-9 * |(n : ℝ)| / a) := by
    intro n hn
    dsimp [P]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre_sq : ((u - (2 * Real.pi * (n : ℝ) : ℝ) * I) ^ 2 / (2 * (a : ℂ))).re =
        ((w.re - a / 2) ^ 2 - (w.im - 2 * Real.pi * (n : ℝ)) ^ 2) / (2 * a) := by
      have hdiv : ∀ c : ℂ, (c / (2 * (a : ℂ))).re = c.re / (2 * a) := by
        intro c
        rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
      rw [hdiv]
      congr 1
      dsimp [u]
      simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    rw [hre_sq, show -9 * |(n : ℝ)| / a = (-18 * |(n : ℝ)|) / (2 * a) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have hre_b : (w.re - a / 2) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
      have h1 : 0 ≤ w.re - a / 2 := by linarith
      have h2 : w.re - a / 2 ≤ Real.pi / 2 := by linarith
      exact pow_le_pow_left₀ h1 h2 2
    have him_b : 3 / 2 * Real.pi * |(n : ℝ)| ≤ |w.im - 2 * Real.pi * (n : ℝ)| := by
      have h1 : 2 * Real.pi * |(n : ℝ)| - |w.im| ≤ |w.im - 2 * Real.pi * (n : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (2 * Real.pi * (n : ℝ)) w.im
        rw [abs_sub_comm, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hπ] at this
        linarith
      rw [abs_of_nonneg him0] at h1
      nlinarith
    have him_sq : (3 / 2 * Real.pi * |(n : ℝ)|) ^ 2 ≤ (w.im - 2 * Real.pi * (n : ℝ)) ^ 2 := by
      rw [← sq_abs (w.im - 2 * Real.pi * (n : ℝ))]
      exact pow_le_pow_left₀ (by positivity) him_b 2
    have hn_sq : |(n : ℝ)| ≤ |(n : ℝ)| ^ 2 := by nlinarith
    have hre_scale : (Real.pi / 2) ^ 2 ≤ (Real.pi / 2) ^ 2 * |(n : ℝ)| ^ 2 := by nlinarith
    have hdiff_le : (Real.pi / 2) ^ 2 * |(n : ℝ)| ^ 2 - (3 / 2 * Real.pi * |(n : ℝ)|) ^ 2 =
        -2 * Real.pi ^ 2 * |(n : ℝ)| ^ 2 := by ring
    nlinarith only [hre_b, him_sq, hre_scale, hdiff_le, hpi2, hn_sq, sq_nonneg |(n : ℝ)|]
  have hP_pos_geom := geometric_bound (C := Real.exp (-9 / a)) (r := Real.exp (-9 / a))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ha))
    (f := fun k : ℕ => P ((k : ℤ) + 1)) (by
      intro k
      have hne : ((k : ℤ) + 1) ≠ 0 := by omega
      refine (hP_norm _ hne).trans ?_
      rw [← pow_succ', ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have habs : |(((k : ℤ) + 1 : ℤ) : ℝ)| = (k : ℝ) + 1 := by
        push_cast; exact abs_of_nonneg (by positivity)
      rw [habs]; push_cast; ring_nf; exact le_rfl)
  have hP_neg_geom := geometric_bound (C := Real.exp (-9 / a)) (r := Real.exp (-9 / a))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ha))
    (f := fun k : ℕ => P (-((k : ℤ) + 1))) (by
      intro k
      have hne : -((k : ℤ) + 1) ≠ 0 := by omega
      refine (hP_norm _ hne).trans ?_
      rw [← pow_succ', ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have habs : |((-((k : ℤ) + 1) : ℤ) : ℝ)| = (k : ℝ) + 1 := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [habs]; push_cast; ring_nf; exact le_rfl)
  have hP_nat : Summable (fun k : ℕ => P (k : ℤ)) :=
    (summable_nat_add_iff 1).1 (by simpa only [Nat.cast_add, Nat.cast_one] using hP_pos_geom.1)
  let R_pois : ℂ := ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) *
    ((∑' k : ℕ, P ((k : ℤ) + 1)) + ∑' k : ℕ, P (-((k : ℤ) + 1)))
  refine ⟨R_pois, ?_, ?_⟩
  · have hsplit_l := tsum_of_nat_of_neg_add_one hpos_sum hneg_sum
    have hsplit_r := tsum_of_nat_of_neg_add_one hP_nat hP_neg_geom.1
    rw [hP_nat.tsum_eq_zero_add] at hsplit_r
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsplit_r
    have hP0 : P 0 = Complex.exp ((w - (a : ℂ) / 2) ^ 2 / (2 * (a : ℂ))) := by
      simp [P, u]
    have htheta_eq : partialTheta q z = ∑' n : ℕ, bilateralTerm a u n := by
      unfold partialTheta; exact (tsum_congr hpos_eq).symm
    have hG_eq : (∑' m : ℕ, bilateralTerm a u (-(m + 1 : ℤ))) =
        ∑' m : ℕ, ((Real.exp (-a * ((m : ℝ) * ((m : ℝ) + 1) / 2)) : ℝ) : ℂ) *
          Complex.exp (-((m + 1 : ℕ) : ℂ) * w) := tsum_congr hneg_eq
    rw [htheta_eq, ← hG_eq]
    have htot : (∑' n : ℕ, bilateralTerm a u n) + (∑' m : ℕ, bilateralTerm a u (-(m + 1 : ℤ))) =
        ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) * P 0 + R_pois := by
      rw [← hsplit_l, hpois, hsqrt_t, hsplit_r]
      dsimp [R_pois]; ring
    rw [← hP0]
    linear_combination htot
  · dsimp [R_pois]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have htri := norm_add_le (∑' k : ℕ, P ((k : ℤ) + 1)) (∑' k : ℕ, P (-((k : ℤ) + 1)))
    have hle := htri.trans (add_le_add hP_pos_geom.2 hP_neg_geom.2)
    have hmul := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (2 * Real.pi / a))
    have h2x : Real.sqrt (2 * Real.pi / a) *
        (Real.exp (-9 / a) * (1 - Real.exp (-9 / a))⁻¹ + Real.exp (-9 / a) * (1 - Real.exp (-9 / a))⁻¹) =
        2 * Real.sqrt (2 * Real.pi / a) * (Real.exp (-9 / a) / (1 - Real.exp (-9 / a))) := by
      rw [div_eq_mul_inv]; ring
    exact hmul.trans_eq h2x

set_option maxHeartbeats 400000 in
/-- Helper choosing a sufficiently large `n : ℕ` so `a = exp (-n)` satisfies all five smallness
bounds simultaneously. -/
private lemma exists_small_a_params {C_d δ Gnorm : ℝ} (hCd : 0 < C_d) (hδ : 0 < δ)
    (hG : 0 < Gnorm) (M : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧
      let a : ℝ := Real.exp (-(n : ℝ))
      a ≤ 1 / 4 ∧
      a * (C_d + (n : ℝ)) + a / 2 < δ ∧
      2 * Real.sqrt (2 * Real.pi / a) * (Real.exp (-9 / a) / (1 - Real.exp (-9 / a))) < Gnorm / 100 ∧
      a * (C_d + (n : ℝ)) ^ 2 + a * (C_d + (n : ℝ)) + a < 1 / 200 ∧
      (M : ℝ) * (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) * Real.exp 1 < Gnorm / 100 := by
  have hexp_ge_cube : ∀ n : ℕ, ((n : ℝ) ^ 3) / 6 ≤ Real.exp (n : ℝ) := by
    intro n
    have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hinv_exp : ∀ n : ℕ, 1 ≤ n → Real.exp (-(n : ℝ)) ≤ 6 / (n : ℝ) ^ 3 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hn_pos 3)]
    have h1 := hexp_ge_cube n
    have h2 : (Real.exp (n : ℝ))⁻¹ ≤ 6 / (n : ℝ) ^ 3 := by
      have := inv_anti₀ (by positivity : 0 < (n : ℝ) ^ 3 / 6) h1
      rwa [inv_div] at this
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hn_pos.le 3)
    have h4 : (6 / (n : ℝ) ^ 3) * (n : ℝ) ^ 3 = 6 := by field_simp [hn_pos.ne']
    linarith
  let B : ℝ := max (C_d + 1) (max ((M : ℝ) + 1) (max (1 / δ) (max (100 / Gnorm) 100)))
  have hB : 100 ≤ B := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hB_pos : 0 < B := by linarith
  have hB2 : 10000 ≤ B ^ 2 := by nlinarith
  have hB3 : 1000000 ≤ B ^ 3 := by rw [pow_succ]; nlinarith
  have hB4 : 100000000 ≤ B ^ 4 := by rw [pow_succ]; nlinarith
  have hB5 : 10000000000 ≤ B ^ 5 := by rw [pow_succ]; nlinarith
  let n : ℕ := Nat.ceil (1000 * B ^ 5)
  have hn_ge5 : 1000 * B ^ 5 ≤ (n : ℝ) := Nat.le_ceil _
  have hn_ge : 1000 * B ^ 4 ≤ (n : ℝ) := by
    have hB5' : B ^ 5 = B ^ 4 * B := by ring
    nlinarith only [hn_ge5, hB, hB4, hB5']
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn2_ge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn3_ge : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by rw [pow_succ]; nlinarith
  refine ⟨n, hn2, ?_⟩
  intro a
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_le_n3 : a ≤ 6 / (n : ℝ) ^ 3 := hinv_exp n (by omega)
  have hB_ge_Cd : C_d + 1 ≤ B := le_max_left _ _
  have hB_ge_M : (M : ℝ) + 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_ge_δ : 1 / δ ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hB_ge_G : 100 / Gnorm ≤ B := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  clear_value B
  have hCd_le_n : C_d + (n : ℝ) ≤ 2 * (n : ℝ) := by
    have hB_le_B4 : B ≤ B ^ 4 := by
      have hB3' : B ^ 4 = B * B ^ 3 := by ring
      nlinarith only [hB, hB3, hB3']
    linarith only [hB_ge_Cd, hB_le_B4, hn_ge]
  have ha_n2 : a * (n : ℝ) ^ 2 ≤ 6 / (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right ha_le_n3 (sq_nonneg (n : ℝ))
    have h2 : (6 / (n : ℝ) ^ 3) * (n : ℝ) ^ 2 = 6 / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith
  have ha_n : a * (n : ℝ) ≤ 6 / (n : ℝ) := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 ha_pos.le
    linarith
  have ha_le_6n : a ≤ 6 / (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 ha_pos.le
    linarith
  have h6n_lt : 6 / (n : ℝ) < 1 / (100 * B ^ 3) := by
    rw [div_lt_div_iff₀ hn_pos (by positivity)]
    have hB4' : B ^ 4 = B ^ 3 * B := by ring
    nlinarith only [hn_ge, hB, hB3, hB4']
  have ha4 : a ≤ 1 / 4 := by
    have h1 : 6 / (n : ℝ) ^ 3 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (pow_pos hn_pos 3) (by norm_num)]
      have : (24 : ℝ) ≤ (n : ℝ) ^ 3 := by
        have h100 : (100 : ℝ) ≤ (n : ℝ) := by linarith
        have h100_2 : (10000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        rw [pow_succ]; nlinarith
      linarith
    linarith
  have hG_lb : 100 / B ≤ Gnorm := by
    rw [div_le_iff₀ hB_pos]
    have := (div_le_iff₀ hG).mp hB_ge_G
    linarith
  refine ⟨ha4, ?_, ?_, ?_, ?_⟩
  · -- a * (C_d + n) + a / 2 < δ
    have h1 : a * (C_d + (n : ℝ)) + a / 2 ≤ 3 * (a * (n : ℝ)) := by
      have hA := mul_le_mul_of_nonneg_left hCd_le_n ha_pos.le
      nlinarith only [hA, ha_pos, hn_ge2]
    have hδ_gt : 1 / B ≤ δ := by
      rw [div_le_iff₀ hB_pos]; have := (div_le_iff₀ hδ).mp hB_ge_δ; linarith
    have h3 : 3 * (1 / (100 * B ^ 3)) < 1 / B := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) hB_pos]
      have hB3' : B ^ 3 = B * B ^ 2 := by ring
      nlinarith only [hB_pos, hB2, hB3']
    linarith
  · -- 2 * sqrt(2π/a) * (exp(-9/a) / (1 - exp(-9/a))) < Gnorm / 100
    have h9a : 36 ≤ 9 / a := by rw [le_div_iff₀ ha_pos]; linarith
    have hexp9_le : Real.exp (-9 / a) ≤ 1 / 2 := by
      rw [show -9 / a = -(9 / a) by ring, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by linarith [Real.add_one_le_exp (9 / a)])
    have hdiv_le : Real.exp (-9 / a) / (1 - Real.exp (-9 / a)) ≤ 2 * Real.exp (-9 / a) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hexp9_le, Real.exp_pos (-9 / a)]
    have hexp9_sq : Real.exp (-9 / a) ≤ a ^ 2 := by
      rw [show -9 / a = -(9 / a) by ring, Real.exp_neg]
      have h1 : (9 / a) ^ 2 / 2 ≤ Real.exp (9 / a) := by
        have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 9 / a) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hs
        linarith [show 0 ≤ 9 / a by positivity]
      have h2 : (1 / a ^ 2) ≤ (9 / a) ^ 2 / 2 := by
        rw [div_pow, div_div, div_le_div_iff₀ (sq_pos_of_pos ha_pos) (by positivity)]
        nlinarith [sq_pos_of_pos ha_pos]
      exact (inv_le_comm₀ (Real.exp_pos _) (sq_pos_of_pos ha_pos)).2 (by rw [← one_div]; linarith)
    have hsqrt_le : Real.sqrt (2 * Real.pi / a) ≤ 3 / a := by
      have h1 : 2 * Real.pi / a ≤ (3 / a) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ ha_pos (sq_pos_of_pos ha_pos)]
        nlinarith [Real.pi_lt_d2, ha4, ha_pos]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    have hprod_le : 2 * Real.sqrt (2 * Real.pi / a) * (Real.exp (-9 / a) / (1 - Real.exp (-9 / a))) ≤ 12 * a := by
      have h1 : Real.sqrt (2 * Real.pi / a) * Real.exp (-9 / a) ≤ 3 * a := by
        have := mul_le_mul hsqrt_le hexp9_sq (Real.exp_pos _).le (by positivity)
        have hsimp : (3 / a) * a ^ 2 = 3 * a := by field_simp [ha_pos.ne']
        linarith
      nlinarith [Real.sqrt_nonneg (2 * Real.pi / a), hdiv_le]
    have h12a : 12 * a < 1 / B := by
      have h2 : 12 * (1 / (100 * B ^ 3)) < 1 / B := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) hB_pos]
        have hB3' : B ^ 3 = B * B ^ 2 := by ring
        nlinarith only [hB_pos, hB2, hB3']
      linarith
    have hG100 : 1 / B ≤ Gnorm / 100 := by
      have h1 := div_le_div_of_nonneg_right hG_lb (by norm_num : (0 : ℝ) ≤ 100)
      have h2 : (100 / B) / 100 = 1 / B := by ring
      linarith only [h1, h2]
    linarith only [hprod_le, h12a, hG100]
  · -- a * (C_d + n)^2 + a * (C_d + n) + a < 1/100
    have hsq : (C_d + (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hCd_le_n 2
      linarith
    have h1 : a * (C_d + (n : ℝ)) ^ 2 + a * (C_d + (n : ℝ)) + a ≤ 7 * (a * (n : ℝ) ^ 2) := by
      have hA := mul_le_mul_of_nonneg_left hsq ha_pos.le
      have hB' := mul_le_mul_of_nonneg_left hCd_le_n ha_pos.le
      have hC1 : a * (n : ℝ) ≤ a * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hn_ge2]) ha_pos.le
      have hC2 : a ≤ a * (n : ℝ) ^ 2 := by nlinarith only [ha_pos, hn2_ge]
      linarith only [hA, hB', hC1, hC2]
    have h2 : 7 * (1 / (100 * B ^ 3)) < 1 / 200 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hB3]
    linarith only [h1, ha_n2, h6n_lt, h2]
  · -- M * (a * M^2 + a * (C_d + n) + a) * exp 1 < Gnorm / 100
    have h6n_lt4 : 6 / (n : ℝ) < 1 / (100 * B ^ 4) := by
      rw [div_lt_div_iff₀ hn_pos (by positivity)]
      have hB5' : B ^ 5 = B ^ 4 * B := by ring
      nlinarith only [hn_ge5, hB, hB4, hB5']
    have hM_le : (M : ℝ) ≤ B := by linarith only [hB_ge_M]
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hterm1 : a * (M : ℝ) ^ 2 ≤ (6 / (n : ℝ)) * B ^ 2 :=
      mul_le_mul ha_le_6n (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2) (by positivity) (by positivity)
    have hterm2 : a * (C_d + (n : ℝ)) + a ≤ 3 * (6 / (n : ℝ)) := by
      have hA := mul_le_mul_of_nonneg_left hCd_le_n ha_pos.le
      linarith only [hA, ha_n, ha_le_6n]
    have hsum_le : a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a ≤ (6 / (n : ℝ)) * (B ^ 2 + 3) := by
      linarith only [hterm1, hterm2]
    have htot_le : (M : ℝ) * (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) * Real.exp 1 ≤
        B * ((6 / (n : ℝ)) * (B ^ 2 + 3)) * 3 := by
      have h1 := mul_le_mul hM_le hsum_le (by positivity) hB_pos.le
      have h2 := mul_le_mul h1 he1.le (Real.exp_pos 1).le (by positivity)
      exact h2
    have hfin : B * ((1 / (100 * B ^ 4)) * (B ^ 2 + 3)) * 3 < 1 / B := by
      have hBne : B ≠ 0 := hB_pos.ne'
      have hEq : B * ((1 / (100 * B ^ 4)) * (B ^ 2 + 3)) * 3 = 3 * (B ^ 2 + 3) / (100 * B ^ 3) := by
        field_simp [hBne]
      rw [hEq, div_lt_div_iff₀ (by positivity) hB_pos]
      have hB3' : B ^ 3 = B * B ^ 2 := by ring
      nlinarith only [hB, hB2, hB3']
    have hstep : B * ((6 / (n : ℝ)) * (B ^ 2 + 3)) * 3 < B * ((1 / (100 * B ^ 4)) * (B ^ 2 + 3)) * 3 := by
      have h1 : (6 / (n : ℝ)) * (B ^ 2 + 3) < (1 / (100 * B ^ 4)) * (B ^ 2 + 3) :=
        mul_lt_mul_of_pos_right h6n_lt4 (by positivity)
      nlinarith only [h1, hB_pos]
    have hG100 : 1 / B ≤ Gnorm / 100 := by
      have h1 := div_le_div_of_nonneg_right hG_lb (by norm_num : (0 : ℝ) ≤ 100)
      have h2 : (100 / B) / 100 = 1 / B := by ring
      linarith only [h1, h2]
    linarith only [htot_le, hstep, hfin, hG100]

/-- Uniform approximation of the negative-index tail `G(e^{-a}, e^w)` by `G₀ = (e^{w₀} - 1)⁻¹`. -/
private lemma neg_tail_approx_G0 {a t₀ C_d : ℝ} {n M : ℕ} {w₀ w G₀ : ℂ}
    (ha : 0 < a) (hCd : 0 < C_d) (ht₀ : 1 < t₀) (hw₀_re : w₀.re = t₀)
    (hw_re : 1 < w.re) (hG₀_lt1 : ‖G₀‖ < 1)
    (hG₀_tsum : G₀ = ∑' m : ℕ, Complex.exp (-((m + 1 : ℕ) : ℂ) * w₀))
    (hdw_le : ‖w - w₀‖ ≤ a * (C_d + (n : ℝ)) + a / 2)
    (hM : 2 * Real.exp (-(M : ℝ)) / (1 - Real.exp (-1)) < ‖G₀‖ / 100)
    (hGerr_lt : (M : ℝ) * (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) * Real.exp 1 < ‖G₀‖ / 100) :
    ‖(∑' m : ℕ, ((Real.exp (-a * ((m : ℝ) * ((m : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        Complex.exp (-((m + 1 : ℕ) : ℂ) * w)) - G₀‖ < ‖G₀‖ / 50 := by
  let g1 : ℕ → ℂ := fun m => ((Real.exp (-a * ((m : ℝ) * ((m : ℝ) + 1) / 2)) : ℝ) : ℂ) *
    Complex.exp (-((m + 1 : ℕ) : ℂ) * w)
  let g0 : ℕ → ℂ := fun m => Complex.exp (-((m + 1 : ℕ) : ℂ) * w₀)
  have hg1_norm : ∀ m : ℕ, ‖g1 m‖ ≤ Real.exp (-1) * Real.exp (-1) ^ m := by
    intro m; dsimp [g1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
      ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    have hre : (-((m + 1 : ℕ) : ℂ) * w).re = -((m : ℝ) + 1) * w.re := by simp [Complex.mul_re]
    rw [hre]; apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ a * ((m : ℝ) * ((m : ℝ) + 1) / 2) := by positivity
    nlinarith
  have hg0_norm : ∀ m : ℕ, ‖g0 m‖ ≤ Real.exp (-1) * Real.exp (-1) ^ m := by
    intro m; dsimp [g0]
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    have hre : (-((m + 1 : ℕ) : ℂ) * w₀).re = -((m : ℝ) + 1) * t₀ := by simp [Complex.mul_re, hw₀_re]
    rw [hre]; apply Real.exp_le_exp.mpr; nlinarith
  have hs1 := (geometric_bound (C := Real.exp (-1)) (r := Real.exp (-1))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)) hg1_norm).1
  have hs0 := (geometric_bound (C := Real.exp (-1)) (r := Real.exp (-1))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)) hg0_norm).1
  have hdiff_tsum : (∑' m : ℕ, g1 m) - G₀ = ∑' m : ℕ, (g1 m - g0 m) := by
    rw [hG₀_tsum, ← hs1.tsum_sub hs0]
  change ‖(∑' m : ℕ, g1 m) - G₀‖ < ‖G₀‖ / 50
  rw [hdiff_tsum, ← (hs1.sub hs0).sum_add_tsum_nat_add M]
  have htail_norm : ‖∑' k : ℕ, (g1 (k + M) - g0 (k + M))‖ ≤
      2 * Real.exp (-(M : ℝ)) / (1 - Real.exp (-1)) := by
    have hgb := geometric_bound (C := 2 * Real.exp (-(M : ℝ))) (r := Real.exp (-1))
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
      (f := fun k : ℕ => g1 (k + M) - g0 (k + M)) (by
        intro k
        have h1 := (norm_sub_le (g1 (k + M)) (g0 (k + M))).trans
          (add_le_add (hg1_norm (k + M)) (hg0_norm (k + M)))
        have h2 : Real.exp (-1) * Real.exp (-1) ^ (k + M) ≤ Real.exp (-(M : ℝ)) * Real.exp (-1) ^ k := by
          rw [pow_add, mul_comm (Real.exp (-1) ^ k), ← Real.exp_nat_mul, mul_neg_one]
          exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by norm_num))
        linarith)
    rw [div_eq_mul_inv]; exact hgb.2
  have hfin_norm : ‖∑ m ∈ Finset.range M, (g1 m - g0 m)‖ ≤
      (M : ℝ) * (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) * Real.exp 1 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ m ∈ Finset.range M,
        ‖g1 m - g0 m‖ ≤ (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) * Real.exp 1 := by
      intro m hm
      have hmM : m < M := Finset.mem_range.mp hm
      let ζ : ℂ := (-a * ((m : ℝ) * ((m : ℝ) + 1) / 2) : ℝ) - ((m + 1 : ℕ) : ℂ) * (w - w₀)
      have hfact : g1 m - g0 m = g0 m * (Complex.exp ζ - 1) := by
        dsimp [g1, g0, ζ]
        rw [Complex.ofReal_exp, ← Complex.exp_add, mul_sub, mul_one, ← Complex.exp_add]
        congr 2; ring
      rw [hfact, norm_mul]
      have hg0_le1 : ‖g0 m‖ ≤ 1 := by
        have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have h2 : Real.exp (-1) ^ m ≤ 1 := pow_le_one₀ (Real.exp_pos _).le h1
        exact (hg0_norm m).trans (mul_le_one₀ h1 (by positivity) h2)
      have hmg0 : ((m + 1 : ℕ) : ℝ) * ‖g0 m‖ ≤ 1 := by
        dsimp [g0]; rw [Complex.norm_exp]
        have hre : (-((m + 1 : ℕ) : ℂ) * w₀).re = -((m + 1 : ℕ) : ℝ) * t₀ := by
          simp [Complex.mul_re, hw₀_re]
        rw [hre]
        have hexp_ge : ((m + 1 : ℕ) : ℝ) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * t₀) := by
          have h1 := Real.add_one_le_exp (((m + 1 : ℕ) : ℝ) * t₀)
          have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * t₀ := by nlinarith
          linarith
        have hle : Real.exp (-((m + 1 : ℕ) : ℝ) * t₀) ≤ (((m + 1 : ℕ) : ℝ))⁻¹ := by
          rw [show -((m + 1 : ℕ) : ℝ) * t₀ = -(((m + 1 : ℕ) : ℝ) * t₀) by ring, Real.exp_neg]
          exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 hexp_ge
        have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ))
        have hcancel : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
        linarith
      have hζ1 : ‖ζ‖ ≤ a * (M : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) * (a * (C_d + (n : ℝ)) + a / 2) := by
        dsimp [ζ]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
          have hm_le : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hmM
          have hm_le' : (m : ℝ) ≤ (M : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_left (by nlinarith only [hm_le, hm_le', Nat.cast_nonneg (α := ℝ) m]) ha.le
        · rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left hdw_le (Nat.cast_nonneg _)
      have hζ_le1 : ‖ζ‖ ≤ 1 := by
        have h1 : (M : ℝ) * (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) * Real.exp 1 < 1 / 100 := by linarith
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
        have he1_ge1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        have hA : a * (M : ℝ) ^ 2 ≤ (M : ℝ) * (a * (M : ℝ) ^ 2) :=
          le_mul_of_one_le_left (by positivity) hM1
        have hB : ((m + 1 : ℕ) : ℝ) * (a * (C_d + (n : ℝ)) + a / 2) ≤
            (M : ℝ) * (a * (C_d + (n : ℝ)) + a) :=
          mul_le_mul hm_le (by linarith) (by positivity) (Nat.cast_nonneg M)
        have hC : a * (M : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) * (a * (C_d + (n : ℝ)) + a / 2) ≤
            (M : ℝ) * (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) := by linarith
        have hD : (M : ℝ) * (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) ≤
            (M : ℝ) * (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) * Real.exp 1 := by
          have : 0 ≤ (M : ℝ) * (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) := by positivity
          nlinarith only [this, he1_ge1]
        linarith
      have hexp_ζ : ‖Complex.exp ζ - 1‖ ≤ ‖ζ‖ * Real.exp 1 := by
        have h1 := Complex.norm_exp_sub_one_le hζ_le1
        have h2 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le.trans' (by norm_num)
        nlinarith only [h1, h2, norm_nonneg ζ]
      have hprod : ‖g0 m‖ * ‖ζ‖ ≤ a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a := by
        have hstep1 : ‖g0 m‖ * ‖ζ‖ ≤ ‖g0 m‖ * (a * (M : ℝ) ^ 2) +
            (((m + 1 : ℕ) : ℝ) * ‖g0 m‖) * (a * (C_d + (n : ℝ)) + a / 2) := by
          have := mul_le_mul_of_nonneg_left hζ1 (norm_nonneg (g0 m))
          linarith
        have hA : ‖g0 m‖ * (a * (M : ℝ) ^ 2) ≤ a * (M : ℝ) ^ 2 :=
          mul_le_of_le_one_left (by positivity) hg0_le1
        have hB : (((m + 1 : ℕ) : ℝ) * ‖g0 m‖) * (a * (C_d + (n : ℝ)) + a / 2) ≤
            a * (C_d + (n : ℝ)) + a / 2 :=
          mul_le_of_le_one_left (by positivity) hmg0
        linarith only [hstep1, hA, hB, ha]
      have hstep2 : ‖g0 m‖ * ‖Complex.exp ζ - 1‖ ≤ (‖g0 m‖ * ‖ζ‖) * Real.exp 1 := by
        have := mul_le_mul_of_nonneg_left hexp_ζ (norm_nonneg (g0 m))
        linarith
      nlinarith only [hstep2, hprod, Real.exp_pos 1]
    calc ∑ m ∈ Finset.range M, ‖g1 m - g0 m‖
        ≤ ∑ _m ∈ Finset.range M, ((a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) * Real.exp 1) :=
          Finset.sum_le_sum hterm_le
      _ = (M : ℝ) * (a * (M : ℝ) ^ 2 + a * (C_d + (n : ℝ)) + a) * Real.exp 1 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have htri := norm_add_le (∑ m ∈ Finset.range M, (g1 m - g0 m)) (∑' k : ℕ, (g1 (k + M) - g0 (k + M)))
  linarith

set_option maxHeartbeats 800000 in
/-- Theorem 2(1) (Kostov arXiv:2501.15866): the outer radius `5` in Theorem 1 cannot be replaced
by any number smaller than `exp(π / 2)`. -/
private theorem theorem2_part1 :
    ∀ r : ℝ, r < Real.exp (Real.pi / 2) →
      ∃ (q : ℝ), 0 < q ∧ q < 1 ∧ ∃ z : ℂ,
        z.im ≠ 0 ∧ 0 ≤ z.re ∧ partialTheta q z = 0 ∧ r < ‖z‖ := by
  intro r hr
  have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  let t_lo : ℝ := max 1 (Real.log (max r 1))
  have ht_lo_lt : t_lo < Real.pi / 2 := by
    dsimp [t_lo]
    apply max_lt hpi2
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    exact max_lt hr (Real.one_lt_exp_iff.mpr (by positivity))
  have ht_lo_ge1 : 1 ≤ t_lo := le_max_left _ _
  let t₀ : ℝ := (t_lo + Real.pi / 2) / 2
  have ht₀_gt1 : 1 < t₀ := by dsimp [t₀]; linarith
  have ht₀_lt : t₀ < Real.pi / 2 := by dsimp [t₀]; linarith
  let δ : ℝ := min ((Real.pi / 2 - t₀) / 2) ((t₀ - t_lo) / 2)
  have hδ : 0 < δ := lt_min (by dsimp [t₀]; linarith) (by dsimp [t₀]; linarith)
  let w₀ : ℂ := (t₀ : ℂ) + (t₀ : ℂ) * I
  let z₀ : ℂ := Complex.exp w₀
  have hz₀_norm : ‖z₀‖ = Real.exp t₀ := by simp [z₀, w₀, Complex.norm_exp]
  have hz₀_gt2 : 2 < ‖z₀‖ := by
    rw [hz₀_norm]
    calc (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans_le' (by norm_num)
      _ < Real.exp t₀ := Real.exp_lt_exp.mpr ht₀_gt1
  have hz₀_sub_ne : z₀ - 1 ≠ 0 := by
    intro h
    have : ‖z₀‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    linarith
  let G₀ : ℂ := (z₀ - 1)⁻¹
  have hG₀_ne : G₀ ≠ 0 := inv_ne_zero hz₀_sub_ne
  have hG₀_pos : 0 < ‖G₀‖ := norm_pos_iff.mpr hG₀_ne
  have hG₀_tsum : G₀ = ∑' m : ℕ, Complex.exp (-((m + 1 : ℕ) : ℂ) * w₀) := by
    have hinv_norm : ‖z₀⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (by linarith)
    have hterm : ∀ m : ℕ, Complex.exp (-((m + 1 : ℕ) : ℂ) * w₀) = z₀⁻¹ * (z₀⁻¹) ^ m := by
      intro m
      dsimp [z₀]
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hinv_norm]
    have hz₀_ne : z₀ ≠ 0 := Complex.exp_ne_zero w₀
    dsimp [G₀]
    field_simp [hz₀_ne, hz₀_sub_ne]
  let model : ℂ → ℂ := fun η => G₀ * (Complex.exp ((1 / 2 : ℂ) * w₀ * η) - 1)
  have hmodel_diff : Differentiable ℂ model :=
    (differentiable_const G₀).mul
      ((Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).sub
        (differentiable_const 1))
  have hw₀_norm : ‖w₀‖ = t₀ * Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : w₀.re = t₀ := by simp [w₀]
    have him : w₀.im = t₀ := by simp [w₀]
    rw [hre, him, show t₀ * t₀ + t₀ * t₀ = t₀ ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg t₀),
      Real.sqrt_sq (by linarith)]
  have hmodel_lb : ∀ η ∈ Metric.sphere (0 : ℂ) 1, ‖G₀‖ / 10 ≤ ‖model η‖ := by
    intro η hη
    have hη1 : ‖η‖ = 1 := by simpa [Metric.mem_sphere] using hη
    have hα_norm : ‖(1 / 2 : ℂ) * w₀ * η‖ = t₀ * Real.sqrt 2 / 2 := by
      rw [norm_mul, norm_mul, hη1, mul_one, hw₀_norm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
    have hlo : 7 / 10 ≤ ‖(1 / 2 : ℂ) * w₀ * η‖ := by
      rw [hα_norm]
      have hsq2 : 14 / 10 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith
    have hhi : ‖(1 / 2 : ℂ) * w₀ * η‖ ≤ 12 / 10 := by
      rw [hα_norm]
      have hsq2 : Real.sqrt 2 < 142 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hpi : Real.pi / 2 < 158 / 100 := by linarith [Real.pi_lt_d2]
      nlinarith
    dsimp [model]
    rw [norm_mul]
    have h1 := norm_exp_sub_one_ge hlo hhi
    nlinarith [hG₀_pos]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * Real.exp (-(M : ℝ)) / (1 - Real.exp (-1)) < ‖G₀‖ / 100 := by
    have htend : Tendsto (fun m : ℕ => 2 * (Real.exp (-1)) ^ m / (1 - Real.exp (-1))) atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).const_mul 2).div_const (1 - Real.exp (-1))
    obtain ⟨M, hM⟩ := (htend.eventually_lt_const (show 0 < ‖G₀‖ / 100 by positivity)).exists
    refine ⟨M, ?_⟩
    rwa [← Real.exp_nat_mul, mul_neg_one] at hM
  let C_d : ℝ := ‖Complex.log G₀‖ + Real.log (2 * Real.pi) + 2 * Real.pi + 10
  have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hCd_pos : 0 < C_d := by
    dsimp [C_d]; linarith [norm_nonneg (Complex.log G₀), Real.pi_pos]
  have hd_le : ∀ a : ℝ, 0 < a → a ≤ 1 / 4 →
      let c_a : ℂ := Complex.log G₀ - ((Real.log (2 * Real.pi / a) / 2 : ℝ) : ℂ) -
        (w₀ - (a : ℂ) / 2) ^ 2 / (2 * (a : ℂ))
      let k : ℤ := -⌊c_a.im / (2 * Real.pi)⌋
      let d_a : ℂ := c_a + ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I
      ‖d_a‖ ≤ C_d + Real.log (1 / a) := by
    intro a ha ha4 c_a k d_a
    have hdim : |d_a.im| ≤ 2 * Real.pi := by
      have him : d_a.im = c_a.im + 2 * Real.pi * (k : ℝ) := by simp [d_a]
      rw [him]
      have hfl1 := Int.floor_le (c_a.im / (2 * Real.pi))
      have hfl2 := Int.lt_floor_add_one (c_a.im / (2 * Real.pi))
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hk_cast : (k : ℝ) = -(⌊c_a.im / (2 * Real.pi)⌋ : ℝ) := by simp [k]
      rw [hk_cast]
      have h1 : (⌊c_a.im / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ c_a.im := (le_div_iff₀ h2pi).mp hfl1
      have h2 : c_a.im < ((⌊c_a.im / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hfl2
      rw [abs_le]; constructor <;> linarith
    have hdre : |d_a.re| ≤ ‖Complex.log G₀‖ + Real.log (2 * Real.pi) + Real.log (1 / a) + 4 := by
      have hre : d_a.re = c_a.re := by simp [d_a]
      rw [hre]
      have hsq_re : ((w₀ - (a : ℂ) / 2) ^ 2 / (2 * (a : ℂ))).re = -t₀ / 2 + a / 8 := by
        rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
        have hre0 : ((w₀ - (a : ℂ) / 2) ^ 2).re = -t₀ * a + a ^ 2 / 4 := by
          simp [w₀, pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring
        rw [hre0]; field_simp [ha.ne']; ring
      have hca_re : c_a.re = (Complex.log G₀).re - Real.log (2 * Real.pi / a) / 2 - (-t₀ / 2 + a / 8) := by
        simp [c_a, hsq_re]
      rw [hca_re]
      have hlog_split : Real.log (2 * Real.pi / a) = Real.log (2 * Real.pi) + Real.log (1 / a) := by
        rw [show 2 * Real.pi / a = (2 * Real.pi) * (1 / a) by ring,
          Real.log_mul (by positivity) (by positivity)]
      have hlog1a : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ ha).2 (by linarith))
      have hre_log : |(Complex.log G₀).re| ≤ ‖Complex.log G₀‖ := Complex.abs_re_le_norm _
      have ht0_b : t₀ < 2 := by linarith [Real.pi_lt_d2]
      rw [hlog_split]
      rw [abs_le] at hre_log ⊢
      constructor <;> linarith
    have hnorm_le : ‖d_a‖ ≤ |d_a.re| + |d_a.im| := Complex.norm_le_abs_re_add_abs_im d_a
    dsimp [C_d]; linarith
  obtain ⟨n, hn2, ha4, hdist_δ, hRpois_lt, herr1_lt, hGerr_lt⟩ :=
    exists_small_a_params hCd_pos hδ hG₀_pos M
  let a : ℝ := Real.exp (-(n : ℝ))
  have ha : 0 < a := Real.exp_pos _
  let q : ℝ := Real.exp (-a)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let c_a : ℂ := Complex.log G₀ - ((Real.log (2 * Real.pi / a) / 2 : ℝ) : ℂ) -
    (w₀ - (a : ℂ) / 2) ^ 2 / (2 * (a : ℂ))
  let k : ℤ := -⌊c_a.im / (2 * Real.pi)⌋
  let d_a : ℂ := c_a + ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I
  let w₁ : ℂ := w₀ + (a : ℂ) * d_a / (w₀ - (a : ℂ) / 2)
  have hlog1a : Real.log (1 / a) = (n : ℝ) := by
    dsimp [a]; rw [one_div, Real.exp_neg, inv_inv, Real.log_exp]
  have hda_norm : ‖d_a‖ ≤ C_d + (n : ℝ) := by
    have := hd_le a ha ha4
    rwa [hlog1a] at this
  have hw₀_sub_ge1 : 1 ≤ ‖w₀ - (a : ℂ) / 2‖ := by
    have him : (w₀ - (a : ℂ) / 2).im = t₀ := by simp [w₀]
    calc (1 : ℝ) ≤ t₀ := ht₀_gt1.le
      _ = |(w₀ - (a : ℂ) / 2).im| := by rw [him, abs_of_pos (by linarith)]
      _ ≤ ‖w₀ - (a : ℂ) / 2‖ := Complex.abs_im_le_norm _
  have hw₀_sub_ne : w₀ - (a : ℂ) / 2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hw₀_sub_ge1; linarith
  have hw₁_dist : ‖w₁ - w₀‖ ≤ a * (C_d + (n : ℝ)) := by
    dsimp [w₁]
    rw [add_sub_cancel_left, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact (div_le_self (by positivity) hw₀_sub_ge1).trans (mul_le_mul_of_nonneg_left hda_norm ha.le)
  let f : ℂ → ℂ := fun η => partialTheta q (Complex.exp (w₁ + ((a / 2 : ℝ) : ℂ) * η))
  have hf_diff : Differentiable ℂ f :=
    (differentiable_partialTheta hq hq').comp
      (Complex.differentiable_exp.comp ((differentiable_const w₁).add
        ((differentiable_const _).mul differentiable_id)))
  have hrouche : ∀ η ∈ Metric.sphere (0 : ℂ) 1, 0 < (f η / model η).re := by
    intro η hη
    have hη1 : ‖η‖ = 1 := by simpa [Metric.mem_sphere] using hη
    let w : ℂ := w₁ + ((a / 2 : ℝ) : ℂ) * η
    have hdw_le : ‖w - w₀‖ ≤ a * (C_d + (n : ℝ)) + a / 2 := by
      have h1 : w - w₀ = (w₁ - w₀) + ((a / 2 : ℝ) : ℂ) * η := by dsimp [w]; ring
      rw [h1]
      have h2 := norm_add_le (w₁ - w₀) (((a / 2 : ℝ) : ℂ) * η)
      rw [norm_mul, hη1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ a / 2)] at h2
      linarith
    have hw_dist : ‖w - w₀‖ < δ := lt_of_le_of_lt hdw_le hdist_δ
    have hw_re_gt1 : 1 < w.re := by
      have h1 : |w.re - t₀| ≤ ‖w - w₀‖ := by simpa [w₀] using Complex.abs_re_le_norm (w - w₀)
      have h2 := (abs_le.mp (h1.trans hw_dist.le)).1
      have hδ2 : δ ≤ (t₀ - t_lo) / 2 := min_le_right _ _
      linarith
    have hw_re_le : w.re ≤ Real.pi / 2 := by
      have h1 : |w.re - t₀| ≤ ‖w - w₀‖ := by simpa [w₀] using Complex.abs_re_le_norm (w - w₀)
      have h2 := (abs_le.mp (h1.trans hw_dist.le)).2
      have hδ1 : δ ≤ (Real.pi / 2 - t₀) / 2 := min_le_left _ _
      linarith
    have hw_im_pos : 0 < w.im := by
      have h1 : |w.im - t₀| ≤ ‖w - w₀‖ := by simpa [w₀] using Complex.abs_im_le_norm (w - w₀)
      have h2 := (abs_le.mp (h1.trans hw_dist.le)).1
      have hδ2 : δ ≤ (t₀ - t_lo) / 2 := min_le_right _ _
      linarith
    have hw_im_le : w.im ≤ Real.pi / 2 := by
      have h1 : |w.im - t₀| ≤ ‖w - w₀‖ := by simpa [w₀] using Complex.abs_im_le_norm (w - w₀)
      have h2 := (abs_le.mp (h1.trans hw_dist.le)).2
      have hδ1 : δ ≤ (Real.pi / 2 - t₀) / 2 := min_le_left _ _
      linarith
    obtain ⟨R_pois, hdecomp, hR_norm⟩ :=
      partialTheta_poisson_decomp ha ha4 (by linarith) hw_re_le hw_im_pos.le hw_im_le
    let err₁ : ℂ := ((a : ℂ) * d_a ^ 2) / (2 * (w₀ - (a : ℂ) / 2) ^ 2) +
      ((w₁ - w₀) - (a : ℂ) / 2) / 2 * η + ((a : ℂ) / 8) * η ^ 2
    have hT0_eq : ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) *
        Complex.exp ((w - (a : ℂ) / 2) ^ 2 / (2 * (a : ℂ))) =
        G₀ * Complex.exp ((1 / 2 : ℂ) * w₀ * η + err₁) := by
      have hexp_ident : (w - (a : ℂ) / 2) ^ 2 / (2 * (a : ℂ)) =
          (Complex.log G₀ - ((Real.log (2 * Real.pi / a) / 2 : ℝ) : ℂ)) +
            ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I + ((1 / 2 : ℂ) * w₀ * η + err₁) := by
        have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        let u₀ : ℂ := w₀ - (a : ℂ) / 2
        let u₁ : ℂ := w₁ - (a : ℂ) / 2
        have hu₁_eq : u₁ = u₀ + (a : ℂ) * d_a / u₀ := by dsimp [u₀, u₁, w₁]; ring
        have hu₀_ne : u₀ ≠ 0 := hw₀_sub_ne
        have hstep1 : u₁ ^ 2 / (2 * (a : ℂ)) = u₀ ^ 2 / (2 * (a : ℂ)) + d_a +
            (a : ℂ) * d_a ^ 2 / (2 * u₀ ^ 2) := by
          rw [hu₁_eq]; field_simp [ha_c, hu₀_ne]; ring
        have hw_eq : w - (a : ℂ) / 2 = u₁ + ((a : ℂ) / 2) * η := by
          dsimp [w, u₁]; push_cast; ring
        have hstep2 : (w - (a : ℂ) / 2) ^ 2 / (2 * (a : ℂ)) =
            u₁ ^ 2 / (2 * (a : ℂ)) + u₁ / 2 * η + ((a : ℂ) / 8) * η ^ 2 := by
          rw [hw_eq]; field_simp [ha_c]; ring
        have hstep3 : u₀ ^ 2 / (2 * (a : ℂ)) + d_a =
            (Complex.log G₀ - ((Real.log (2 * Real.pi / a) / 2 : ℝ) : ℂ)) +
              ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I := by
          dsimp [u₀, d_a, c_a]; ring
        have hstep4 : u₁ / 2 * η = (1 / 2 : ℂ) * w₀ * η + ((w₁ - w₀) - (a : ℂ) / 2) / 2 * η := by
          dsimp [u₁]; ring
        dsimp [err₁]
        rw [hstep2, hstep1, hstep3, hstep4]
        dsimp [u₀]; ring
      rw [hexp_ident, Complex.exp_add, Complex.exp_add, Complex.exp_sub, Complex.exp_log hG₀_ne,
        show Complex.exp (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I) = 1 by
          rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I k,
        mul_one]
      have hsqrt_exp : Complex.exp ((Real.log (2 * Real.pi / a) / 2 : ℝ) : ℂ) =
          ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
        congr 1; ring
      rw [hsqrt_exp]
      have hsq_ne : ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsq_ne]
    have herr₁_norm : ‖err₁‖ < 1 / 200 := by
      have h1 : ‖((a : ℂ) * d_a ^ 2) / (2 * (w₀ - (a : ℂ) / 2) ^ 2)‖ ≤ a * (C_d + (n : ℝ)) ^ 2 := by
        rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ha.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have hden : 1 ≤ 2 * ‖w₀ - (a : ℂ) / 2‖ ^ 2 := by nlinarith
        exact (div_le_self (by positivity) hden).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hda_norm 2) ha.le)
      have h2 : ‖((w₁ - w₀) - (a : ℂ) / 2) / 2 * η‖ ≤ a * (C_d + (n : ℝ)) + a / 2 := by
        rw [norm_mul, hη1, mul_one, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have hsub := norm_sub_le (w₁ - w₀) ((a : ℂ) / 2)
        have ha2 : ‖(a : ℂ) / 2‖ = a / 2 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
        linarith only [hsub, ha2, hw₁_dist, ha, norm_nonneg (w₁ - w₀ - (a : ℂ) / 2)]
      have h3 : ‖((a : ℂ) / 8) * η ^ 2‖ ≤ a / 8 := by
        rw [norm_mul, norm_pow, hη1, one_pow, mul_one, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ha.le, show ‖(8 : ℂ)‖ = 8 by norm_num]
      have htri : ‖err₁‖ ≤ ‖((a : ℂ) * d_a ^ 2) / (2 * (w₀ - (a : ℂ) / 2) ^ 2)‖ +
          ‖((w₁ - w₀) - (a : ℂ) / 2) / 2 * η‖ + ‖((a : ℂ) / 8) * η ^ 2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith only [htri, h1, h2, h3, herr1_lt, ha]
    have hT0_err : ‖G₀ * Complex.exp ((1 / 2 : ℂ) * w₀ * η + err₁) -
        G₀ * Complex.exp ((1 / 2 : ℂ) * w₀ * η)‖ < ‖G₀‖ / 25 := by
      rw [← mul_sub, Complex.exp_add, show Complex.exp ((1 / 2 : ℂ) * w₀ * η) * Complex.exp err₁ -
          Complex.exp ((1 / 2 : ℂ) * w₀ * η) =
          Complex.exp ((1 / 2 : ℂ) * w₀ * η) * (Complex.exp err₁ - 1) by ring,
        norm_mul, norm_mul]
      have hexp_main : ‖Complex.exp ((1 / 2 : ℂ) * w₀ * η)‖ ≤ 4 := by
        rw [Complex.norm_exp]
        have hre_le : ((1 / 2 : ℂ) * w₀ * η).re ≤ 12 / 10 := by
          have hα_norm : ‖(1 / 2 : ℂ) * w₀ * η‖ = t₀ * Real.sqrt 2 / 2 := by
            rw [norm_mul, norm_mul, hη1, mul_one, hw₀_norm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
          have hsq2 : Real.sqrt 2 < 142 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have hpi : Real.pi / 2 < 158 / 100 := by linarith [Real.pi_lt_d2]
          exact (Complex.re_le_norm _).trans (by rw [hα_norm]; nlinarith)
        calc Real.exp ((1 / 2 : ℂ) * w₀ * η).re ≤ Real.exp (12 / 10) := Real.exp_le_exp.mpr hre_le
          _ ≤ Real.exp (4 / 3) := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ 4 := by
            have hpow : Real.exp (4 / 3 : ℝ) ^ 3 < 4 ^ 3 := by
              rw [← Real.exp_nat_mul, show (3 : ℕ) * (4 / 3 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num,
                Real.exp_nat_mul]
              have he : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
              calc Real.exp 1 ^ 4 < (11 / 4 : ℝ) ^ 4 := by gcongr
                _ < 4 ^ 3 := by norm_num
            exact (lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow).le
      have hexp_err : ‖Complex.exp err₁ - 1‖ < 1 / 100 := by
        have h := Complex.norm_exp_sub_one_le (x := err₁) (by linarith)
        linarith
      have h12 : ‖Complex.exp ((1 / 2 : ℂ) * w₀ * η)‖ * ‖Complex.exp err₁ - 1‖ < 1 / 25 := by
        nlinarith only [hexp_main, hexp_err, norm_nonneg (Complex.exp ((1 / 2 : ℂ) * w₀ * η)),
          norm_nonneg (Complex.exp err₁ - 1)]
      nlinarith only [hG₀_pos, h12]
    let G_w : ℂ := ∑' m : ℕ, ((Real.exp (-a * ((m : ℝ) * ((m : ℝ) + 1) / 2)) : ℝ) : ℂ) *
      Complex.exp (-((m + 1 : ℕ) : ℂ) * w)
    have hG₀_lt1 : ‖G₀‖ < 1 := by
      dsimp [G₀]; rw [norm_inv]
      apply inv_lt_one_of_one_lt₀
      have := norm_sub_norm_le z₀ 1
      rw [norm_one] at this; linarith
    have hG_err : ‖G_w - G₀‖ < ‖G₀‖ / 50 :=
      neg_tail_approx_G0 ha hCd_pos ht₀_gt1 (by simp [w₀]) hw_re_gt1 hG₀_lt1 hG₀_tsum hdw_le hM hGerr_lt
    have hdiff_lt : ‖f η - model η‖ < ‖model η‖ := by
      have hf_eq : f η - model η =
          (G₀ * Complex.exp ((1 / 2 : ℂ) * w₀ * η + err₁) - G₀ * Complex.exp ((1 / 2 : ℂ) * w₀ * η)) +
            R_pois - (G_w - G₀) := by
        dsimp [f, model, G_w, q]
        rw [show w₁ + ((a / 2 : ℝ) : ℂ) * η = w from rfl, hdecomp, hT0_eq]
        ring
      rw [hf_eq]
      have h1 := norm_sub_le
        ((G₀ * Complex.exp ((1 / 2 : ℂ) * w₀ * η + err₁) - G₀ * Complex.exp ((1 / 2 : ℂ) * w₀ * η)) + R_pois)
        (G_w - G₀)
      have h2 := norm_add_le
        (G₀ * Complex.exp ((1 / 2 : ℂ) * w₀ * η + err₁) - G₀ * Complex.exp ((1 / 2 : ℂ) * w₀ * η))
        R_pois
      have hm_lb := hmodel_lb η hη
      linarith
    have hm_ne : model η ≠ 0 := by
      intro h0; have := hmodel_lb η hη; rw [h0, norm_zero] at this; linarith
    have hdiv_lt1 : ‖f η / model η - 1‖ < 1 := by
      rw [show f η / model η - 1 = (f η - model η) / model η by field_simp [hm_ne],
        norm_div, div_lt_one (norm_pos_iff.mpr hm_ne)]
      exact hdiff_lt
    have hre1 : 1 - (f η / model η).re ≤ ‖(1 : ℂ) - f η / model η‖ := by
      simpa using Complex.re_le_norm ((1 : ℂ) - f η / model η)
    rw [norm_sub_rev] at hre1
    linarith
  have hsph_f : ∀ η ∈ Metric.sphere (0 : ℂ) 1, f η ≠ 0 := by
    intro η hη h0; have := hrouche η hη; simp [h0] at this
  have hsph_m : ∀ η ∈ Metric.sphere (0 : ℂ) 1, model η ≠ 0 := by
    intro η hη h0; have := hmodel_lb η hη; rw [h0, norm_zero] at this; linarith
  obtain ⟨Lf, hLf_ball, hLf_iff, hLf_int⟩ := circleIntegral_logDeriv_eq_card hf_diff zero_lt_one hsph_f
  obtain ⟨Lm, _, hLm_iff, hLm_int⟩ := circleIntegral_logDeriv_eq_card hmodel_diff zero_lt_one hsph_m
  have hfc : ContinuousOn (deriv f) (Metric.sphere (0 : ℂ) 1) :=
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hf_diff.differentiableOn).deriv.continuousOn.mono
      (Set.subset_univ _)
  have hmc : ContinuousOn (deriv model) (Metric.sphere (0 : ℂ) 1) :=
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).2 hmodel_diff.differentiableOn).deriv.continuousOn.mono
      (Set.subset_univ _)
  have heq := circleIntegral_logDeriv_eq_of_re_pos zero_lt_one (fun η _ => hf_diff η)
    (fun η _ => hmodel_diff η) hfc hmc hrouche
  rw [hLf_int, hLm_int] at heq
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', Complex.I_ne_zero]
  have hlen_eq : Lf.length = Lm.length := Nat.cast_injective (mul_left_cancel₀ h2piI heq)
  have h0_mem : (0 : ℂ) ∈ Lm := (hLm_iff 0 (by simp)).mp (by simp [model])
  have hLf_nonempty : Lf ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen_eq
    have : Lm = [] := List.eq_nil_of_length_eq_zero hlen_eq.symm
    rw [this] at h0_mem; simp at h0_mem
  obtain ⟨η, rest, hLf_cons⟩ := List.exists_cons_of_ne_nil hLf_nonempty
  have hη_mem : η ∈ Lf := by rw [hLf_cons]; exact List.mem_cons_self ..
  have hη_ball : ‖η‖ < 1 := by simpa [Metric.mem_ball] using hLf_ball η hη_mem
  have hf_zero : f η = 0 := (hLf_iff η (hLf_ball η hη_mem)).mpr hη_mem
  let w : ℂ := w₁ + ((a / 2 : ℝ) : ℂ) * η
  let z : ℂ := Complex.exp w
  have hw_dist : ‖w - w₀‖ < δ := by
    have h1 : w - w₀ = (w₁ - w₀) + ((a / 2 : ℝ) : ℂ) * η := by dsimp [w]; ring
    rw [h1]
    have h2 := norm_add_le (w₁ - w₀) (((a / 2 : ℝ) : ℂ) * η)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ a / 2)] at h2
    have h3 : (a / 2) * ‖η‖ ≤ a / 2 := mul_le_of_le_one_right (by positivity) hη_ball.le
    linarith
  have hw_re_gt : t_lo < w.re := by
    have h1 : |w.re - t₀| ≤ ‖w - w₀‖ := by simpa [w₀] using Complex.abs_re_le_norm (w - w₀)
    have h2 := (abs_le.mp (h1.trans hw_dist.le)).1
    have hδ2 : δ ≤ (t₀ - t_lo) / 2 := min_le_right _ _
    linarith
  have hw_im_pos : 0 < w.im := by
    have h1 : |w.im - t₀| ≤ ‖w - w₀‖ := by simpa [w₀] using Complex.abs_im_le_norm (w - w₀)
    have h2 := (abs_le.mp (h1.trans hw_dist.le)).1
    have hδ2 : δ ≤ (t₀ - t_lo) / 2 := min_le_right _ _
    linarith
  have hw_im_lt : w.im < Real.pi / 2 := by
    have h1 : |w.im - t₀| ≤ ‖w - w₀‖ := by simpa [w₀] using Complex.abs_im_le_norm (w - w₀)
    have h2 := (abs_le.mp (h1.trans hw_dist.le)).2
    have hδ1 : δ ≤ (Real.pi / 2 - t₀) / 2 := min_le_left _ _
    linarith
  refine ⟨q, hq, hq', z, ?_, ?_, hf_zero, ?_⟩
  · have hsin : 0 < Real.sin w.im := Real.sin_pos_of_pos_of_lt_pi hw_im_pos (by linarith [Real.pi_pos])
    have him : z.im = Real.exp w.re * Real.sin w.im := Complex.exp_im w
    exact (mul_pos (Real.exp_pos _) hsin).ne' |> fun h => by rwa [him]
  · have hcos : 0 ≤ Real.cos w.im := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hw_im_lt⟩).le
    rw [show z.re = Real.exp w.re * Real.cos w.im from Complex.exp_re w]
    exact mul_nonneg (Real.exp_pos _).le hcos
  · rw [show ‖z‖ = Real.exp w.re from Complex.norm_exp w]
    have h1 : Real.log (max r 1) < w.re := lt_of_le_of_lt (le_max_right _ _) hw_re_gt
    have h2 : max r 1 < Real.exp w.re := (Real.log_lt_iff_lt_exp (by positivity)).mp h1
    exact lt_of_le_of_lt (le_max_left r 1) h2


/-- Theorem 1 (parent conjunct): nonreal zeros with `Re(z) ≥ 0` lie in `1 < ‖z‖ < 5`. -/
private theorem theorem1 :
    ∀ (q : ℝ), 0 < q → q < 1 → ∀ z : ℂ,
      z.im ≠ 0 → 0 ≤ z.re → partialTheta q z = 0 →
      1 < ‖z‖ ∧ ‖z‖ < 5 := by
  intro q hq hq' z _ hre hzero
  refine ⟨lt_of_not_ge (fun h => disk hq hq' h hzero), ?_⟩
  rcases le_total (1 / 9 : ℝ) q with h | h
  · exact lt_of_not_ge (fun t => large_q_bound hq hq' h hre t hzero)
  have b := small hq h z hre
  norm_num [hzero] at b

end OMA.P_arxiv_2501_15866_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15866_c2.main :=
  ⟨OMA.P_arxiv_2501_15866_c2.theorem1,
   OMA.P_arxiv_2501_15866_c2.theorem2_part1,
   OMA.P_arxiv_2501_15866_c2.theorem2_part2,
   OMA.P_arxiv_2501_15866_c2.theorem3⟩
