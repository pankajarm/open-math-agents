import OMAStatements.S_mse_4507749_c2
import Mathlib

namespace ZetaG

open OMA.S_mse_4507749_c2 Polynomial Filter Topology

/-- exponential generating function -/
noncomputable def S (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, a n * x ^ n / n.factorial

theorem summ {a : ℕ → ℝ} {M l : ℝ} (h : ∀ n, |a n| ≤ M * l ^ n) (x : ℝ) :
    Summable fun n : ℕ => a n * x ^ n / n.factorial := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|l| * |x|)).mul_left |M|) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, abs_pow, mul_pow]
  have h1 : |a n| ≤ |M| * |l| ^ n := (h n).trans ((le_abs_self _).trans (by rw [abs_mul, abs_pow]))
  rw [← mul_div_assoc, ← mul_assoc]
  gcongr

theorem S_exp (l x : ℝ) : HasSum (fun n : ℕ => l ^ n * x ^ n / n.factorial) (Real.exp (l * x)) := by
  have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (l * x)
  rw [← Real.exp_eq_exp_ℝ] at this
  simpa [mul_pow] using this

theorem S_bound {a : ℕ → ℝ} {M l : ℝ} (h : ∀ n, |a n| ≤ M * l ^ n) {x : ℝ} (hx : 0 ≤ x) :
    |S a x| ≤ M * Real.exp (l * x) := by
  have h1 := (S_exp l x).mul_left M
  have := tsum_of_norm_bounded (f := fun n : ℕ => a n * x ^ n / n.factorial) h1 fun n => by
    rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg hx n), ← mul_div_assoc, ← mul_assoc]
    gcongr
    exact h n
  exact this

theorem S_deriv {a : ℕ → ℝ} {M : ℝ} (h : ∀ n, |a n| ≤ M) (x : ℝ) :
    HasDerivAt (S a) (S (fun n => a (n + 1)) x) x := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  have hsum : Summable fun n : ℕ => M * ((n : ℝ) * (|x| + 1) ^ (n - 1) / n.factorial) := by
    refine Summable.mul_left _ ?_
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_pow_div_factorial (|x| + 1)).congr fun n => ?_
    rw [Nat.factorial_succ]; push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hx : x ∈ Metric.ball (0 : ℝ) (|x| + 1) := by simp
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (y : ℝ) => a n * y ^ n / n.factorial)
    (g' := fun (n : ℕ) (y : ℝ) => a n * ((n : ℝ) * y ^ (n - 1)) / n.factorial) hsum Metric.isOpen_ball
    (convex_ball (0 : ℝ) (|x| + 1)).isPreconnected
    (fun n y _ => ((hasDerivAt_pow n y).const_mul (a n)).div_const _)
    (fun n y hy => ?_) hx (summ (M := M) (l := 1) (by simpa using h) x) hx
  · have e : ∑' n : ℕ, a n * ((n : ℝ) * x ^ (n - 1)) / n.factorial = S (fun n => a (n + 1)) x := by
      have hs : Summable fun n : ℕ => a n * ((n : ℝ) * x ^ (n - 1)) / n.factorial := by
        refine Summable.of_norm_bounded hsum fun n => ?_
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, abs_pow, mul_div_assoc]
        gcongr
        · exact h n
        · linarith
      rw [hs.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, zero_add, S, Nat.add_sub_cancel]
      refine tsum_congr fun n => ?_
      rw [Nat.factorial_succ]; push_cast
      have : (n.factorial : ℝ) ≠ 0 := by positivity
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [← e]; exact key
  · have hy' : |y| ≤ |x| + 1 := by simpa using (Metric.mem_ball.1 hy).le
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, abs_pow, mul_div_assoc]
    gcongr
    exact h n

theorem S_iter {a : ℕ → ℝ} {M : ℝ} (h : ∀ n, |a n| ≤ M) (i : ℕ) :
    iteratedDeriv i (S a) = S (fun n => a (n + i)) := by
  induction i with
  | zero => exact iteratedDeriv_zero
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [(S_deriv (a := fun n => a (n + i)) (fun n => h _) x).deriv]
    congr 1; ext n; congr 1; ring

theorem S_smooth {a : ℕ → ℝ} {M : ℝ} (h : ∀ n, |a n| ≤ M) : ∀ N : ℕ, ContDiff ℝ N (S a) := by
  intro N
  have : ContDiff ℝ (⊤ : ℕ∞) (S a) := by
    refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
    rw [S_iter h]
    exact fun x => (S_deriv (a := fun n => a (n + m)) (fun n => h _) x).differentiableAt
  exact this.of_le (by exact_mod_cast le_top)

/-- a polynomial that is `O(e^(-δx))` vanishes -/
theorem poly_zero (P : ℝ[X]) (h : Tendsto (fun x => P.eval x) atTop (𝓝 0)) : P = 0 := by
  by_contra hP
  have h1 := (Polynomial.tendsto_nhds_iff P).1 h
  exact hP (leadingCoeff_eq_zero.1 h1.1)

theorem poly_exp (P : ℝ[X]) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x => |P.eval x| * Real.exp (-δ * x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x => P.eval x * Real.exp (-δ * x)) atTop (𝓝 0) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa [add_mul] using hp.add hq
    | monomial n c =>
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) δ hδ
      simp only [Real.rpow_natCast] at this
      simpa [mul_assoc] using this.const_mul c
  have := h1.abs
  simpa [abs_mul] using this

/-- main step: infinitely many exponential rates exclude a linear differential equation -/
theorem core (D : ℕ → ℝ → ℝ) (c : ℝ) (hc : 0 < c) (l : ℕ → ℝ) (hl : StrictAnti l) (hpos : ∀ k, 0 < l k)
    (H : ∀ K i, ∃ C, ∀ x, 0 ≤ x →
      |D i x - ∑ k ∈ Finset.range K, c * l k ^ i * Real.exp (l k * x)| ≤ C * Real.exp (l K * x))
    (r : ℕ) (q : ℕ → ℝ[X]) (p : ℝ[X]) (x₀ : ℝ)
    (h : ∀ x, x₀ < x → ∑ i ∈ Finset.range (r + 1), (q i).eval x * D i x = p.eval x) : ∀ i ≤ r, q i = 0 := by
  let P : ℕ → ℝ[X] := fun k => ∑ i ∈ Finset.range (r + 1), C (l k ^ i) * q i
  have hP : ∀ K, P K = 0 := by
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ih =>
      choose B hB using H (K + 1)
      have hδ : 0 < l K - l (K + 1) := sub_pos.2 (hl (Nat.lt_succ_self K))
      refine poly_zero _ ?_
      have lim : Tendsto (fun x => (∑ i ∈ Finset.range (r + 1),
          B i * (|(q i).eval x| * Real.exp (-(l K - l (K + 1)) * x)) + |p.eval x| * Real.exp (-(l K) * x)) / c) atTop (𝓝 0) := by
        have h1 := (tendsto_finset_sum (Finset.range (r + 1)) fun i _ => (poly_exp (q i) hδ).const_mul (B i)).add
          (poly_exp p (hpos K))
        simpa using h1.div_const c
      refine squeeze_zero_norm' ?_ lim
      filter_upwards [eventually_gt_atTop x₀, eventually_ge_atTop 0] with x hx hx0
      have e1 : ∑ i ∈ Finset.range (r + 1), (q i).eval x * (D i x -
          ∑ k ∈ Finset.range (K + 1), c * l k ^ i * Real.exp (l k * x)) =
          p.eval x - c * Real.exp (l K * x) * (P K).eval x := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [h x hx]
        congr 1
        have e2 : ∀ k, ∑ i ∈ Finset.range (r + 1), (q i).eval x * (c * l k ^ i * Real.exp (l k * x)) =
            c * Real.exp (l k * x) * (P k).eval x := fun k => by
          simp only [P, eval_finset_sum, eval_mul, eval_C, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [e2]
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        intro k hk
        rw [ih k (Finset.mem_range.1 hk)]; simp
      have e3 : c * Real.exp (l K * x) * |(P K).eval x| ≤
          ∑ i ∈ Finset.range (r + 1), |(q i).eval x| * (B i * Real.exp (l (K + 1) * x)) + |p.eval x| := by
        have : c * Real.exp (l K * x) * (P K).eval x = p.eval x - ∑ i ∈ Finset.range (r + 1), (q i).eval x * (D i x -
          ∑ k ∈ Finset.range (K + 1), c * l k ^ i * Real.exp (l k * x)) := by rw [e1]; ring
        have h4 : c * Real.exp (l K * x) * |(P K).eval x| = |c * Real.exp (l K * x) * (P K).eval x| := by
          rw [abs_mul, abs_of_pos (mul_pos hc (Real.exp_pos _))]
        rw [h4, this]
        refine (abs_sub _ _).trans ?_
        rw [add_comm]
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        gcongr
        exact hB i x hx0
      rw [Real.norm_eq_abs, le_div_iff₀ hc]
      have e4 : |(P K).eval x| * c = (c * Real.exp (l K * x) * |(P K).eval x|) * Real.exp (-(l K) * x) := by
        have : Real.exp (l K * x) * Real.exp (-(l K) * x) = 1 := by rw [← Real.exp_add]; simp
        linear_combination (-(c * |(P K).eval x|)) * this
      rw [e4]
      refine (mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have : Real.exp (-(l K - l (K + 1)) * x) = Real.exp (l (K + 1) * x) * Real.exp (-(l K) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
  intro i hi
  ext m
  let R : ℝ[X] := ∑ j ∈ Finset.range (r + 1), C ((q j).coeff m) * X ^ j
  have hR : R = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective hl.injective).mono ?_)
    rintro _ ⟨k, rfl⟩
    have := congrArg (fun Q : ℝ[X] => Q.coeff m) (hP k)
    simp only [P, finset_sum_coeff, coeff_C_mul, coeff_zero] at this
    show R.eval (l k) = 0
    simp only [R, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have := congrArg (fun Q : ℝ[X] => Q.coeff i) hR
  simpa [R, finset_sum_coeff, coeff_C_mul, coeff_X_pow, Nat.lt_succ_of_le hi, Nat.lt_succ_iff, hi] using this

/-- from the coefficients to the differential equation -/
theorem seq (a : ℕ → ℝ) (c c' : ℝ) (hc : 0 < c) (l : ℕ → ℝ) (hl : StrictAnti l) (hpos : ∀ k, 0 < l k)
    (H : ∀ K, ∃ B, ∀ n, |a n - ∑ k ∈ Finset.range K, (c * l k ^ n + c' * (-l k) ^ n)| ≤ B * l K ^ n)
    (hb : ∃ M, ∀ n, |a n| ≤ M) : (∀ N : ℕ, ContDiff ℝ N (S a)) ∧ SolvesNoLinearODE (S a) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨S_smooth hM, ?_⟩
  refine core (fun i => iteratedDeriv i (S a)) c hc l hl hpos fun K i => ?_
  obtain ⟨B, hB⟩ := H K
  rw [S_iter hM]
  refine ⟨B * l K ^ i + ∑ k ∈ Finset.range K, |c'| * l k ^ i, fun x hx => ?_⟩
  have h1 : ∀ n, |a (n + i) - ∑ k ∈ Finset.range K, (c * l k ^ (n + i) + c' * (-l k) ^ (n + i))| ≤
      (B * l K ^ i) * l K ^ n := fun n => (hB (n + i)).trans (le_of_eq (by ring))
  have h2 := S_bound h1 hx
  have h3 : S (fun n => a (n + i) - ∑ k ∈ Finset.range K, (c * l k ^ (n + i) + c' * (-l k) ^ (n + i))) x =
      S (fun n => a (n + i)) x - ∑ k ∈ Finset.range K, (c * l k ^ i * Real.exp (l k * x) +
        c' * (-l k) ^ i * Real.exp (-l k * x)) := by
    have s1 := (summ (a := fun n => a (n + i)) (M := M) (l := 1) (fun n => by simpa using hM _) x).hasSum
    have s2 := hasSum_sum (s := Finset.range K) fun k _ =>
      ((S_exp (l k) x).mul_left (c * l k ^ i)).add ((S_exp (-l k) x).mul_left (c' * (-l k) ^ i))
    have s3 := (s1.sub s2).tsum_eq
    refine Eq.trans ?_ s3
    refine tsum_congr fun n => ?_
    rw [sub_mul, sub_div, Finset.sum_mul, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [pow_add, pow_add]; ring
  rw [h3, Finset.sum_add_distrib] at h2
  set A := ∑ k ∈ Finset.range K, c * l k ^ i * Real.exp (l k * x)
  set A' := ∑ k ∈ Finset.range K, c' * (-l k) ^ i * Real.exp (-l k * x)
  have h4 : |A'| ≤ (∑ k ∈ Finset.range K, |c'| * l k ^ i) * Real.exp (l K * x) := by
    have h5 : |A'| ≤ ∑ k ∈ Finset.range K, |c'| * l k ^ i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (hpos k), Real.abs_exp]
      refine mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (pow_nonneg (hpos k).le _)) ?_
      rw [Real.exp_le_one_iff]
      have := mul_nonneg (hpos k).le hx; linarith
    refine h5.trans (le_mul_of_one_le_right (Finset.sum_nonneg fun k _ =>
      mul_nonneg (abs_nonneg _) (pow_nonneg (hpos k).le _)) ?_)
    exact Real.one_le_exp (mul_nonneg (hpos K).le hx)
  have e : S (fun n => a (n + i)) x - A = (S (fun n => a (n + i)) x - (A + A')) + A' := by ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h2 h4)

theorem zsum {s : ℕ} (hs : 2 ≤ s) : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ s := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow (p := s) |>.2 (by omega))
  simpa using this

/-- tail of the zeta series -/
theorem tail (K s : ℕ) (hs : 2 ≤ s) :
    |zeta s - ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1)) ^ s| ≤
      (((K : ℝ) + 1) ^ 2 * zeta 2) * (1 / ((K : ℝ) + 1)) ^ s := by
  have h1 := (zsum hs).sum_add_tsum_nat_add K
  simp only [one_div_pow]
  rw [zeta, ← h1, add_sub_cancel_left]
  have h2 := (summable_nat_add_iff K).2 (zsum hs)
  have h3 := (summable_nat_add_iff K).2 (zsum le_rfl)
  rw [abs_of_nonneg (tsum_nonneg fun n => by positivity)]
  have h4 : ∑' k : ℕ, 1 / (((k + K : ℕ) : ℝ) + 1) ^ 2 ≤ zeta 2 := by
    rw [zeta, ← (zsum le_rfl).sum_add_tsum_nat_add K]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => by positivity)
  have h5 : ∑' k : ℕ, 1 / (((k + K : ℕ) : ℝ) + 1) ^ s ≤
      ∑' k : ℕ, (((K : ℝ) + 1) ^ 2 * (1 / ((K : ℝ) + 1) ^ s)) * (1 / (((k + K : ℕ) : ℝ) + 1) ^ 2) := by
    refine h2.tsum_le_tsum (fun k => ?_) (h3.mul_left _)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    have e1 : ((K : ℝ) + 1) ^ 2 * (1 / ((K : ℝ) + 1) ^ (2 + t)) = 1 / ((K : ℝ) + 1) ^ t := by
      rw [pow_add]; field_simp
    rw [e1, pow_add, ← one_div_mul_one_div, mul_comm]
    gcongr
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  refine h5.trans ?_
  rw [tsum_mul_left]
  have : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 * (1 / ((K : ℝ) + 1) ^ s) := by positivity
  calc _ ≤ (((K : ℝ) + 1) ^ 2 * (1 / ((K : ℝ) + 1) ^ s)) * zeta 2 := mul_le_mul_of_nonneg_left h4 this
    _ = _ := by ring

theorem zeta_nonneg (s : ℕ) : 0 ≤ zeta s := tsum_nonneg fun n => by positivity

theorem zeta_le {s : ℕ} (hs : 2 ≤ s) : |zeta s| ≤ zeta 2 := by
  simpa using tail 0 s hs

/-- finitely many exceptions do not matter -/
theorem fix (e : ℕ → ℝ) (B l : ℝ) (hl : 0 < l) (h : ∀ n, 2 ≤ n → |e n| ≤ B * l ^ n) : ∃ B', ∀ n, |e n| ≤ B' * l ^ n := by
  refine ⟨|B| + |e 0| + |e 1| / l, fun n => ?_⟩
  have p0 := abs_nonneg B
  have p1 := abs_nonneg (e 0)
  have p2 : 0 ≤ |e 1| / l := by positivity
  have pn := pow_pos hl n
  match n, h n with
  | 0, _ => simp only [pow_zero, mul_one]; linarith
  | 1, _ =>
    have : |e 1| / l * l = |e 1| := by field_simp
    rw [pow_one, add_mul, this]
    have : 0 ≤ (|B| + |e 0|) * l := by positivity
    linarith
  | n + 2, h =>
    refine (h (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [le_abs_self B]

theorem anti1 : StrictAnti fun k : ℕ => 1 / ((k : ℝ) + 1) := fun a b h => by
  have : (a : ℝ) < b := by exact_mod_cast h
  show 1 / ((b : ℝ) + 1) < 1 / ((a : ℝ) + 1)
  gcongr

theorem anti2 : StrictAnti fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2 := fun a b h =>
  pow_lt_pow_left₀ (anti1 h) (by positivity) two_ne_zero

theorem one : (∀ N : ℕ, ContDiff ℝ N F₁) ∧ SolvesNoLinearODE F₁ := by
  have e : F₁ = S fun n => if n < 2 then 0 else zeta n := by
    ext x
    rw [F₁, S]
    refine Eq.trans ?_ ((add_left_injective 2).tsum_eq (f := fun n : ℕ => (if n < 2 then 0 else zeta n) * x ^ n / n.factorial) ?_)
    · simp
    · intro n hn
      rcases lt_or_ge n 2 with h | h
      · exact (hn (by simp [h])).elim
      · exact ⟨n - 2, by simp; omega⟩
  rw [e]
  refine seq _ 1 0 one_pos _ anti1 (fun k => by positivity) (fun K => ?_) ⟨zeta 2, fun n => ?_⟩
  · refine fix _ (((K : ℝ) + 1) ^ 2 * zeta 2) _ (by positivity) fun n hn => ?_
    simpa [not_lt.2 hn] using tail K n hn
  · split_ifs with h
    · simpa using zeta_nonneg 2
    · exact zeta_le (not_lt.1 h)

theorem two : (∀ N : ℕ, ContDiff ℝ N F₂) ∧ SolvesNoLinearODE F₂ := by
  have e : F₂ = S fun n => if n < 1 then 0 else zeta (2 * n) := by
    ext x
    rw [F₂, S]
    refine Eq.trans ?_ ((add_left_injective 1).tsum_eq (f := fun n : ℕ => (if n < 1 then 0 else zeta (2 * n)) * x ^ n / n.factorial) ?_)
    · simp
    · intro n hn
      rcases lt_or_ge n 1 with h | h
      · exact (hn (by simp [h])).elim
      · exact ⟨n - 1, by simp; omega⟩
  rw [e]
  refine seq _ 1 0 one_pos _ anti2 (fun k => by positivity) (fun K => ?_) ⟨zeta 2, fun n => ?_⟩
  · refine fix _ (((K : ℝ) + 1) ^ 2 * zeta 2) _ (by positivity) fun n hn => ?_
    have := tail K (2 * n) (by omega)
    simpa [show n ≠ 0 by omega, pow_mul] using this
  · split_ifs with h
    · simpa using zeta_nonneg 2
    · exact zeta_le (by omega)

theorem three : (∀ N : ℕ, ContDiff ℝ N F₃) ∧ SolvesNoLinearODE F₃ := by
  have e : F₃ = S fun n => if n < 2 ∨ Odd n then 0 else zeta n := by
    ext x
    rw [F₃, S]
    have hi : Function.Injective fun n : ℕ => 2 * (n + 1) := fun a b h => by simp at h; exact h
    refine Eq.trans ?_ (hi.tsum_eq (f := fun n : ℕ => (if n < 2 ∨ Odd n then 0 else zeta n) * x ^ n / n.factorial) ?_)
    · refine tsum_congr fun n => ?_
      have : ¬ (2 * (n + 1) < 2 ∨ Odd (2 * (n + 1))) := by
        rintro (h | h)
        · omega
        · exact (Nat.not_odd_iff_even.2 (even_two_mul _)) h
      simp only [if_neg this]
    · intro n hn
      by_cases h : n < 2 ∨ Odd n
      · exact (hn (by simp only [if_pos h, zero_mul, zero_div])).elim
      · push Not at h
        obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 h.2
        exact ⟨m - 1, by simp; omega⟩
  rw [e]
  refine seq _ (1/2) (1/2) (by norm_num) _ anti1 (fun k => by positivity) (fun K => ?_) ⟨zeta 2, fun n => ?_⟩
  · refine fix _ (((K : ℝ) + 1) ^ 2 * zeta 2) _ (by positivity) fun n hn => ?_
    rcases Nat.even_or_odd n with h | h
    · have h' : ¬ (n < 2 ∨ Odd n) := by
        rintro (h1 | h1)
        · omega
        · exact Nat.not_odd_iff_even.2 h h1
      have e2 : ∀ y : ℝ, 1 / 2 * y ^ n + 1 / 2 * (-y) ^ n = y ^ n := fun y => by rw [h.neg_pow]; ring
      simp only [if_neg h', e2]
      exact tail K n hn
    · have e2 : ∀ y : ℝ, 1 / 2 * y ^ n + 1 / 2 * (-y) ^ n = 0 := fun y => by rw [h.neg_pow]; ring
      simp only [if_pos (Or.inr h), e2]
      simpa using mul_nonneg (mul_nonneg (by positivity) (zeta_nonneg 2)) (by positivity)
  · split_ifs with h
    · simpa using zeta_nonneg 2
    · push Not at h; exact zeta_le h.1

end ZetaG

theorem OMA.solution : type_of% @OMA.S_mse_4507749_c2.main :=
  ⟨fun n => ⟨ZetaG.one.1 n, ZetaG.two.1 n, ZetaG.three.1 n⟩, ZetaG.one.2, ZetaG.two.2, ZetaG.three.2⟩
